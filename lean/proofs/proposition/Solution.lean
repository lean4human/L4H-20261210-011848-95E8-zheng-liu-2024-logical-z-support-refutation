-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Quantum.Information.StabilizerLogicalZSupportRefutation

open D5.S3.Quantum.Information D5.S3.Quantum.Measurement

private abbrev UpstreamPauli := StabilizerPairLocalUnitaryInequivalence.Pauli

private def encodePauli : LogicalZSupport.Pauli → UpstreamPauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private def decodePauli : UpstreamPauli → LogicalZSupport.Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private theorem decode_encode (p : LogicalZSupport.Pauli) :
    decodePauli (encodePauli p) = p := by
  cases p <;> rfl

private theorem encode_decode (p : UpstreamPauli) : encodePauli (decodePauli p) = p := by
  cases p <;> rfl

private def encodeWord {n : ℕ} (w : LogicalZSupport.Word n) : Fin n → UpstreamPauli :=
  fun i => encodePauli (w i)

private def decodeWord {n : ℕ} (w : Fin n → UpstreamPauli) : LogicalZSupport.Word n :=
  fun i => decodePauli (w i)

private theorem encode_decode_word {n : ℕ} (w : Fin n → UpstreamPauli) :
    encodeWord (decodeWord w) = w :=
  funext fun i => encode_decode (w i)

private theorem encodeWord_injective {n : ℕ} :
    Function.Injective (encodeWord (n := n)) := by
  intro u v h
  funext i
  have hi : encodePauli (u i) = encodePauli (v i) := congrFun h i
  simpa only [decode_encode] using congrArg decodePauli hi

private theorem encode_letter_mul (p q : LogicalZSupport.Pauli) :
    encodePauli (p.mul q) =
      StabilizerPovmMaximalEntanglementRefutation.letterProduct (encodePauli p) (encodePauli q) := by
  cases p <;> cases q <;> rfl

private theorem encode_mul {n : ℕ} (u v : LogicalZSupport.Word n) :
    encodeWord (LogicalZSupport.wordMul u v) =
      StabilizerLogicalZSupportRefutation.wmul (encodeWord u) (encodeWord v) :=
  funext fun i => encode_letter_mul (u i) (v i)

private theorem encode_letter_anticommutes (p q : LogicalZSupport.Pauli) :
    StabilizerPairLocalUnitaryInequivalence.anticomm (encodePauli p) (encodePauli q) =
      p.anticommutes q := by
  cases p <;> cases q <;> rfl

private theorem commute_encode {n : ℕ} (u v : LogicalZSupport.Word n) :
    StabilizerLogicalZSupportRefutation.Commutes (encodeWord u) (encodeWord v) ↔
      LogicalZSupport.Commutes u v := by
  unfold StabilizerLogicalZSupportRefutation.Commutes LogicalZSupport.Commutes
  simp only [encodeWord, encode_letter_anticommutes]

private theorem encode_fold {n r : ℕ} (g : Fin r → LogicalZSupport.Word n)
    (b : Fin r → Bool) (indices : List (Fin r)) :
    encodeWord (indices.foldr (fun j w => if b j then LogicalZSupport.wordMul (g j) w else w)
      (fun _ => .I)) =
    indices.foldr
      (fun j w => if b j then StabilizerLogicalZSupportRefutation.wmul (encodeWord (g j)) w else w)
      (fun _ => .I) := by
  induction indices with
  | nil => rfl
  | cons j indices ih =>
      by_cases hj : b j = true
      · simp only [List.foldr_cons, if_pos hj, encode_mul, ih]
      · simp only [List.foldr_cons, if_neg hj, ih]

private theorem stabilizer_encode {n r : ℕ} (g : Fin r → LogicalZSupport.Word n)
    (w : LogicalZSupport.Word n) :
    StabilizerLogicalZSupportRefutation.InStabilizer (fun j => encodeWord (g j)) (encodeWord w) ↔
      LogicalZSupport.InStabilizer g w := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, encodeWord_injective ((encode_fold g b (List.finRange r)).trans hb)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (encode_fold g b (List.finRange r)).symm.trans (congrArg encodeWord hb)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply StabilizerLogicalZSupportRefutation.result
  intro n r g hcode
  let localGenerators : Fin r → LogicalZSupport.Word n := fun j => decodeWord (g j)
  have hgen : (fun j => encodeWord (localGenerators j)) = g :=
    funext fun j => encode_decode_word (g j)
  have localCode : LogicalZSupport.IsStabilizerCode localGenerators := by
    refine ⟨?_, ?_, hcode.2.2⟩
    · intro a b
      apply (commute_encode (localGenerators a) (localGenerators b)).mp
      simpa only [localGenerators, encode_decode_word] using hcode.1 a b
    · intro b hb
      apply hcode.2.1 b
      have hproduct :
          (List.finRange r).foldr
              (fun j w => if b j then
                StabilizerLogicalZSupportRefutation.wmul (encodeWord (localGenerators j)) w
              else w) (fun _ => (.I : UpstreamPauli)) =
            encodeWord (LogicalZSupport.subsetProduct localGenerators b) :=
        (encode_fold localGenerators b (List.finRange r)).symm
      rw [hb] at hproduct
      simp only [localGenerators, encode_decode_word] at hproduct
      simpa only [encodeWord, encodePauli] using! hproduct
  obtain ⟨z, hz, hsupport⟩ := h n r localGenerators localCode
  let j : Fin (n - r) := ⟨0, Nat.sub_pos_of_lt hcode.2.2⟩
  let L := z j
  have hL := hz.1 j
  refine ⟨encodeWord L, ?_, ?_, ?_⟩
  · intro a
    have hcomm := (commute_encode L (localGenerators a)).mpr (hL.1 a)
    simpa only [localGenerators, encode_decode_word] using hcomm
  · intro hmem
    apply hL.2
    apply (stabilizer_encode localGenerators L).mp
    simpa only [hgen] using hmem
  · intro s hs
    have hs' : LogicalZSupport.InStabilizer localGenerators (decodeWord s) :=
      (stabilizer_encode localGenerators (decodeWord s)).mp (by
        simpa only [hgen, encode_decode_word] using hs)
    obtain ⟨i, hi⟩ := hsupport j (decodeWord s) hs'
    refine ⟨i, ?_⟩
    have hletter := congrFun (encode_mul (decodeWord s) L) i
    rw [encode_decode_word] at hletter
    exact hletter.symm.trans (congrArg encodePauli hi)
