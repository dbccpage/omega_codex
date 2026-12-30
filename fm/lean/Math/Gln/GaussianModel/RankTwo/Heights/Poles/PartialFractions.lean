import Gln.GaussianModel.RankTwo.Heights.Poles.AttainedHulls
import Gln.GaussianModel.RankTwo.Heights.Poles.NeutralSection

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Set
open Fractions hiding exists_section exists_next

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k₀ k : SubField Ω} {ε : ℝ} {F P Q : Sys Ω} (𝒞 : Cost k₀ k) (h : k.Rich) (h₀ : k₀.Rich) (up : k₀ ≤ k)
include h h₀ up

theorem exists_next (f : F.Over k₀ ⊤) (a : old k₀ F.kernel) (pq : Gen k₀ P Q) (e : 0 < ε) :
    ∃ G R, IsSection k₀ G ∧ Gen k₀ G F ∧ Gen k₀ (P * G) R ∧ Gen k₀ R (Q * F) ∧ ∀ M Λ, M.Over k ⊤ → 0 ≤ Λ →
      (∀ c d c' d', 𝒞.Hull (Q * M) Λ c d → 𝒞.Hull (P * M * F) Λ c' d' → 𝒞.Hull (R * M) Λ (c + c') (d + d' - (P * M).hull k Λ)) ∧
      ∃ Y, Gen k (P * M) Y ∧ Gen k Y (Q * M) ∧ (Q * M).hull k (Λ / 2) + ((Y * F).hull k Λ - Y.hull k (Λ / 2)) ≤
        (R * M).hull k Λ + tail k (Q * M * F) Λ + tail k (Q * M) Λ + ε * Λ := by
  rw [← F.sys_source] at f ⊢
  generalize F.source = N, F.kernel = A at *
  obtain ⟨S, s, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 f
  obtain ⟨G, U, u, sub, oG, kG, le, rG, gen, hall⟩ := exists_section h h₀ up s n oN a oA (mul_pos e r)
  obtain ⟨P, Q, B, V, v, d, oP, oQ, oB, g, rfl, rfl⟩ := pq.exists_off u
  have sec : IsSection k₀ (sys G A) := ⟨Sys.over_sys.2 ⟨kG, trivial, gen ▸ r⟩, by simp [rG, gen]⟩
  have eN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : exc (Y ⊓ N) (B ⊔ A) = exc Y B * exc N A := excess_inf_sup_of_on_compl₂ y b (by sites) (by sites)
  have sN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : sys Y B * sys N A = sys (Y ⊓ N) (B ⊔ A) := sys_mul y b (by sites) (by sites)
  have sG {Y B : Ω.Sub Unit} (y : On Uᶜ Y) (b : On Uᶜ B) : sys Y B * sys G A = sys (Y ⊓ G) (B ⊔ A) := sys_mul y b (by sites) (by sites)
  have off {Y : Ω.Sub Unit} (y : On Uᶜ Y) : On Sᶜ Y := On.mono y (compl_subset_compl.2 sub)
  have all {k P Q B} (up : k₀ ≤ k) (g : Generates k P Q B) (p : On Uᶜ P) (q : On Uᶜ Q) (b : On Uᶜ B) :
      Generates k (P ⊓ G) (Q ⊓ N) (B ⊔ A) ∧ Between k (P ⊓ G) (Q ⊓ G ⊔ P ⊓ N) (Q ⊓ N) :=
    ⟨⟨k.inf g.lo (up kG), k.inf g.hi (up n), inf_le_inf g.le le, by rw [excess_inf_sup_of_on_compl₂ p b (by sites) (by sites), gen, eN (off q) (off b), g.eq],
      eN (off q) (off b) ▸ mul_pos g.pos r⟩, Class.sup _ (k.inf g.hi (up kG)) (k.inf g.lo (up n)), le_sup_of_le_left (inf_le_inf_right _ g.le),
      sup_le (inf_le_inf_left _ le) (inf_le_inf_right _ g.le)⟩
  have mul {M : Sys Ω} (m : M.Over k ⊤) : ∃ P' Q' B', On Uᶜ P' ∧ On Uᶜ Q' ∧ On Uᶜ B' ∧ Generates k P' Q' B' ∧ sys P B * M = sys P' B' ∧
      sys Q B * M = sys Q' B' ∧ sys (Q ⊓ G ⊔ P ⊓ N) (B ⊔ A) * M = sys (Q' ⊓ G ⊔ P' ⊓ N) (B' ⊔ A) := by
    clear hall eN sN sG off all
    obtain ⟨M, C, W, -, d', oM, oC, rfl⟩ := M.exists_off (u.union v)
    replace oM := On.compl oM d'; replace oC := On.compl oC d'
    refine ⟨P ⊓ M, Q ⊓ M, B ⊔ C, by sites, by sites, by sites,
      Generates.mul { g with lo := up g.lo, hi := up g.hi } m oP oQ oB (by sites) (by sites), ?_, ?_, ?_⟩ <;> rw [sys_mul (by sites) (by sites) oM oC]
    rw [Indep.sup_inf (by sites) (by sites), inf_right_comm, inf_right_comm P, sup_right_comm]
  have ⟨g', b'⟩ := all le_rfl g (On.compl oP d) (On.compl oQ d) (On.compl oB d)
  refine ⟨_, _, sec, Generates.gen ⟨kG, n, le, gen, r⟩, sG (On.compl oP d) (On.compl oB d) ▸ (g'.lower b').gen,
    sN (off (On.compl oQ d)) (off (On.compl oB d)) ▸ (g'.upper b').gen, fun M Λ m l => ?_⟩
  obtain ⟨P, Q, B, p, q, b, g, eP, eQ, eR⟩ := mul m
  have ⟨g', b'⟩ := all up g p q b
  rw [eP, eQ, eR]
  refine ⟨fun c d c' d' x y => ?_, ?_⟩
  · rw [← sec.hull_mul h up (by simpa using g.lo) l, mul_comm, sG p b]
    replace x := x.mul sec
    rw [mul_comm, sG q b] at x
    exact x.sup (sN (off p) (off b) ▸ y) l (le_inf (inf_le_inf_right G g.le) (inf_le_inf_left P le)) (g'.eq ▸ g'.pos) (g'.lower b').eq.ge
  obtain ⟨Y, y, oY, lo, hi, i⟩ := hall P Q B Λ p q b g.lo g.hi g.le l
  refine ⟨_, (g.lower ⟨y, lo, hi⟩).gen, (g.upper ⟨y, lo, hi⟩).gen, ?_⟩
  simp only [sN (off q) (off b), sN oY (off b), tail_sys, Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN oY (off b), (g.upper ⟨y, lo, hi⟩).eq]
  have := g.pos
  have := mul_le_mul_of_nonneg_right (rawHull_le_add_excess (k := k) (Λ := Λ / 2) (by positivity) Q Y B) r.le
  field_simp; linarith

theorem exists_fractions (f : F.Over k₀ ⊤) (a : old k₀ F.kernel) (e : 0 < ε) (n : ℕ) :
    ∃ P B, IsSection k₀ P ∧ Gen k₀ P B ∧ Gen k₀ B (F ^ n) ∧ ∀ M Λ, M.Over k ⊤ → 0 ≤ Λ →
      (∀ c d c' d', 𝒞.Hull M Λ c d → 𝒞.Hull (M * F) Λ c' d' → 𝒞.Hull (B * M) Λ (c + n * c') (d + n * (d' - M.hull k Λ))) ∧
      ∀ g τ, tail k (F ^ n * M) Λ ≤ τ → (∀ Y : Sys Ω, Y.Over k ⊤ → Sys.Covers k 0 Y M → Y.hull k (Λ / 2) + g ≤ (Y * F).hull k Λ) →
        M.hull k Λ + n * (g - 3 * τ - ε * Λ) ≤ (B * M).hull k Λ := by
  have trans {k : SubField Ω} {X Y Z} (x : Gen k X Y) (y : Gen k Y Z) : Gen k X Z := by
    rw [gen_iff] at *; exact ⟨x.1.trans y.1, x.2.1.trans y.2.1, y.2.2⟩
  have mul {k₀ k : SubField Ω} {X Y M} (x : Gen k₀ X Y) (up : k₀ ≤ k) (m : M.Over k ⊤) : Gen k (X * M) (Y * M) :=
    have ⟨_, e, o⟩ := gen_iff.1 x; gen_iff.2 ⟨(x.isSub up).mul_right m.source, by simp [e], (o.mono up le_rfl).mul m⟩
  induction n with
  | zero =>
    have : Gen k₀ (1 : Sys Ω) 1 := gen_iff.2 ⟨.refl (Sys.Over.one (F := ⊤)).source, rfl, .one⟩
    exact ⟨1, 1, .one, this, by simpa, by simp +contextual⟩
  | succ n ih =>
  obtain ⟨P, Q, p, pq, q, ih⟩ := ih
  obtain ⟨G, R, sec, gf, pr, rq, next⟩ := exists_next 𝒞 h h₀ up f a pq e
  refine ⟨_, R, p.mul sec, pr, trans rq (mul q le_rfl f), fun M Λ m l => ?_⟩
  obtain ⟨⟨cost, grow⟩, cost', Y, lo, hi, hall⟩ := And.intro (ih M Λ m l) (next M Λ m l)
  refine ⟨fun c d c' d' x y => ?_, fun g τ t y => ?_⟩
  · convert cost' _ _ _ _ (cost _ _ _ _ x y) (mul_assoc P M F ▸ y.mul p) using 1 <;> push_cast [p.hull_mul h up m.source l] <;> ring
  have o := (gen_iff.1 hi).2.2
  have t₁ : tail k (Q * M * F) Λ ≤ τ := by
    rw [mul_right_comm]; exact ((mul (mul q le_rfl f) up m).tail_le le_rfl l).trans t
  have t₂ {X : Sys Ω} (x : X.Over k ⊤) : tail k X Λ ≤ tail k (X * F) Λ := by
    simpa only [tail, sec.hull_mul h up x.source l, sec.hull_mul h up x.source (div_nonneg l zero_le_two), mul_comm F] using (mul gf up x).tail_le le_rfl l
  have a := grow g τ ((t₂ (((f.mono up le_rfl).pow n).mul m)).trans (by rwa [mul_right_comm])) y
  have b := y Y (gen_iff.1 lo).2.2 fun Z z Λ l => by
    have ⟨s, e, _⟩ := gen_iff.1 (mul lo le_rfl z)
    rw [← p.hull_mul h up (m.mul z).source l, ← mul_assoc, zero_mul, add_zero, Sys.hull_eq_div, Sys.hull_eq_div, e]
    exact div_le_div_of_nonneg_right (s.raw_le_raw l) (Sys.rank_nonneg _)
  have c := t₂ o
  have d := Sys.hull_mono (X := Q * M) (k := k) (div_nonneg l zero_le_two) (half_le_self l)
  simp only [tail] at *
  push_cast; linarith

end RankTwoForms.Heights.Poles
