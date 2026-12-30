import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.OppositeLayer
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.DirectLayer
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.InclusionCriterion
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace SteinbergRankThree.Fractions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k k' F : SubField Ω} {C : Class Ω} {ι κ : Type} [Finite ι] [Finite κ] {N A B B' E Q Y Z : Ω.Sub Unit} {θ l δ ε : ℝ}

theorem relImage_inf_pow {X : Ω.Sub (ι ⊕ κ)} {B : Ω.Sub ι} (x : Indep X Q) (b : Indep B Q) :
    (X ⊓ Q.pow _).relImage (B ⊓ Q.pow _) = X.relImage B ⊓ Q.pow _ := by
  rw [relImage, relImage, ← map_inf_pow (by indep)]
  congr 1; ext; simp; tauto

namespace Imitates
variable (h : Imitates k θ l N A B B')
include h

theorem rk_inf_le (z : k Z) : rk (A ⊓ Z) ≤ l * rk Z := by
  linarith [h.stable, excess_bot₂ Z ▸ rawHull_le (N := A) (A := ⊥) h.nonneg z, excess_eq_rank_sub_rank_inf₂ A Z]

theorem le_rk {K : Ω.Sub Unit} (z : k Z) (i : Indep A K) : rk A * rk K ≤ l * rk Z + exc (A ⊓ K) Z := by
  grw [← i.rk_inf, rk_le_rk_add_excess _ (A ⊓ Z), excess_inf_right_of_le₂ inf_le_left, h.rk_inf_le z]

theorem dist_le {X : Ω.Sub (Unit ⊕ Unit)} (x : k X) (n : Indep N X) (a : Indep A X) :
    dist (A ⊓ X.relImage B) (A ⊓ (X ⊓ N.pow _).relImage B') ≤ 7 * θ * rk A := by
  have := h.source; have := h.mem; have := h.indep; have := h.indep_source
  have θ0 := (exc_nonneg ..).trans h.near
  have const {D : Ω.Sub Unit} (i : Indep D N) : l * rk (D ⊓ N) ≤ (rk D + θ) * rk A := by
    rw [i.rk_inf]; linarith [mul_le_mul_of_nonneg_left h.tight (rk_nonneg D), mul_le_mul_of_nonneg_right (rk_le_one D) θ0]
  have near : exc (A ⊓ X.relImage B) ((X ⊓ N.pow _).relImage B') ≤ θ * rk A := by
    have e := relImage_inf_pow a.symm h.indep.symm
    rw [pow_unit, inf_comm _ A, inf_comm _ A] at e
    grw [← e, exc_relImage_le₂, excess_eq_zero₂.2 (inf_le_inf_left _ (Lin.Sub.pow_mono h.le)), zero_add, h.near]
  have ker := h.le_rk (Z := B' ⊓ (X ⊓ N.pow _).comap .inl) (K := B ⊓ X.comap .inl) (by in_class) (by sites)
  have e₁ : exc (A ⊓ (B ⊓ X.comap .inl)) (B' ⊓ (X ⊓ N.pow _).comap .inl) ≤ exc (A ⊓ B) B' :=
    le_trans (excess_mono₃ (c := A ⊓ B ⊓ (X ⊓ N.pow _).comap .inl) (fun y m => ⟨⟨m.1, m.2.1⟩, m.2.2, mem_pow.2 (Sum.rec (fun _ => by simpa using h.le m.1) fun _ => by simp)⟩) le_rfl) (excess_inf_right_le ..)
  have dom := h.le_rk (Z := B' ⊔ X.map .fst ⊓ N) (K := B ⊔ X.map .fst) (by in_class) (by sites)
  have e₂ : exc (A ⊓ (B ⊔ X.map .fst)) (B' ⊔ X.map .fst ⊓ N) ≤ exc (A ⊓ B) B' := by
    grw [h.indep.inf_sup (by sites), excess_sup_sup, excess_eq_zero₂.2 (le_inf inf_le_right (inf_le_of_left_le h.le)), add_zero]
  have e₃ : (X ⊓ N.pow _).comap .inr ≤ X.comap .inr ⊓ N := fun y m => ⟨m.1, by simpa using mem_pow.1 m.2 (.inr ())⟩
  have rank := congr(l * $(rk_relImage (X ⊓ N.pow _) B'))
  rw [map_inf_pow n.symm, pow_unit] at rank
  rw [dist_eq_two_mul_excess, excess_inf_right_of_le₂ inf_le_left, Indep.rk_inf (Q := X.relImage B) (by sites)]
  linarith [h.rk_inf_le (Z := (X ⊓ N.pow _).relImage B') (Class.relImage _ (by in_class) h.mem), h.near, h.small,
    const (D := X.map .fst) (by sites), const (D := X.comap .inr) (by sites), mul_le_mul_of_nonneg_left (rk_mono e₃) h.nonneg,
    congr(l * $(rk_sup_add_inf B' (X.map .fst ⊓ N))), congr(rk A * $(rk_sup_add_inf B (X.map .fst))), congr(rk A * $(rk_relImage X B))]

end Imitates

structure Layers (k : SubField Ω) (θ l : ℝ) (N A B B' E Y : Ω.Sub Unit) : Prop extends Imitates k θ l N A B B' where
  definedOver_opposite : old k A
  definedOver_direct : old k E
  sections : k Y
  indep_direct : Indep E ((N.prod A).prod (B.prod B'))
  indep_sections : Indep Y B
  lt_one : rk E < 1
  lies : exc Y (A ⊔ E) ≤ 7 * θ * rk A * (1 - rk E)
  generates : (rk A - 7 * θ * rk A) * (1 - rk E) ≤ exc Y E

structure KeepsHulls (k k' : SubField Ω) (σ : PartialFieldEmb F Ω) : Prop where
  mem ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ : k X → k' (σ X)
  le {A : Ω.Sub Unit} {l : ℝ} : F A → 0 ≤ l → rawHull k l A ⊥ ≤ rawHull k' l (σ A) ⊥

theorem Layers.map (h : Layers k θ l N A B B' E Y) (r : k.Rich) (le : k ≤ F) {σ : PartialFieldEmb F Ω} (s : KeepsHulls k k' σ) (a : F A) (b : F B) (e : F E) :
    Layers k' θ l (σ N) (σ A) (σ B) (σ B') (σ E) (σ Y) :=
  have n : F N := le h.source; have b' : F B' := le h.mem; have y : F Y := le h.sections
  { source := s.mem h.source
    mem := s.mem h.mem
    le := σ.mono a n h.le
    pos := by simpa only [σ.rk_eq a] using h.pos
    nonneg := h.nonneg
    indep_source := σ.toPPoint.indep n b h.indep_source
    indep := σ.toPPoint.indep a b h.indep
    stable := (σ.rk_eq a).trans_le (h.stable.trans (s.le a h.nonneg))
    tight := by simpa only [σ.rk_eq a, σ.rk_eq n] using h.tight
    near := by simpa only [σ.rk_eq a, ← σ.map_inf a b, σ.exc_apply_apply (F.inf a b) b'] using h.near
    small := by simpa only [σ.rk_eq a, σ.rk_eq b, σ.rk_eq b'] using h.small
    definedOver_opposite := r.compatible_with_map σ le s.mem a h.definedOver_opposite
    definedOver_direct := r.compatible_with_map σ le s.mem e h.definedOver_direct
    sections := s.mem h.sections
    indep_direct := by
      rw [← σ.map_prod n a, ← σ.map_prod b b', ← σ.map_prod (by in_class) (by in_class)]
      exact σ.toPPoint.indep e (by in_class) h.indep_direct
    indep_sections := σ.toPPoint.indep y b h.indep_sections
    lt_one := (σ.rk_eq e).trans_lt h.lt_one
    lies := by simpa only [σ.rk_eq a, σ.rk_eq e, ← σ.map_sup a e, σ.exc_apply_apply y (Class.sup _ a e)] using h.lies
    generates := by simpa only [σ.rk_eq a, σ.rk_eq e, σ.exc_apply_apply y e] using h.generates }

variable [Complete Ω] (r : k.Rich)
include r

theorem Layers.into (h : Layers k θ l N A B B' E Y) {X : Ω.Sub (Unit ⊕ Unit)} (x : k X) (q : k Q) (θ0 : 0 < θ) (d : 7 * θ ≤ ε * exc Q (X.relImage B))
    (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) : Into k (16 * ε) (sys Q (X.relImage B)) (sys ⊤ E) := by
  have := h.indep; have := h.indep_source; have := h.indep_sections; have := h.source
  have j := h.indep_direct
  simp only [indep_prod] at j
  obtain ⟨⟨_, _⟩, _, _⟩ := j
  wlog i : Indep ((N.prod A).prod (E.prod Y)) (X.prod Q) generalizing X Q with H
  · obtain ⟨g, f, i⟩ := exists_perm_indep (W := (N.prod A).prod (E.prod Y)) (B := B) (by sites) (X.prod Q)
    have e : (perm g X).relImage B = perm g (X.relImage B) := by simp [f]
    simpa only [e, sys_perm] using H (k.perm_mem g x) (k.perm_mem g q) (by rwa [e, Emb.excess_hom_eq]) (by simpa using i)
  simp only [indep_prod, prod_indep] at i
  obtain ⟨⟨⟨n, a⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := i
  exact into_of_sections r h.definedOver_opposite h.definedOver_direct q (Class.relImage _ (by in_class) h.mem) h.sections (by sites) (by sites) h.pos h.lt_one
    ((mul_pos_iff_of_pos_left ε0).1 (by linarith)) (h.dist_le x n a) h.lies h.generates d ε0.le ε1

theorem exists_pack (B : Ω.Sub ι) : ∃ (Φ : Ω.Sub (ι ⊕ Unit)) (Q : _), k Φ ∧ k Q ∧ 0 < rk Q ∧ Indep Q B ∧ Φ.relPreimage (Φ.relImage B) = B ⊓ Q.pow ι := by
  cases isEmpty_or_nonempty ι
  · exact ⟨⊤, ⊤, Class.top _, Class.top _, by simp, by simp, by ext x; simp only [Subsingleton.elim x 0, zero_mem]⟩
  obtain ⟨Φ, p, m⟩ := r.packings ι
  obtain ⟨g, i⟩ := exists_indep B Φ
  replace p := p.perm g
  exact ⟨_, _, k.perm_mem g m, k.packBase (k.perm_mem g m), p.rk_base ▸ inv_pos.2 (Nat.cast_pos.2 Nat.card_pos), i.base.symm,
    by rw [← p.packs.unpack_pack, relImage, relPreimage, inf_comm, inf_comm (comap _ B)]; rfl⟩

variable (le : k ≤ F) (s : k.Swaps F) (c : ∀ g {X : Ω.Sub Unit}, C X → C (perm g X)) (kc : k.toClass ≤ C) (cf : C ≤ F.toClass)
  (none : ∀ A, F A → NoEntropy k A)
include s c kc cf none

theorem exists_layers (b : C B) (θ0 : 0 < θ) : ∃ l N A B' E Y, C A ∧ C E ∧ Layers k θ l N A B B' E Y := by
  have o := r.swaps_iff_le_exchangeable.1 s
  obtain ⟨l, N, A, B', a, h⟩ := exists_imitates r (o (cf b)) c kc b (none _ (cf b)) θ0
  obtain ⟨S, T, -, t, d, oa, ob⟩ := h.indep.exists_countable
  obtain ⟨R, cr, sub, on, oa', ob'⟩ := Site.exists_large ((Site.eventually_subset t).and ((eventually_on N).and ((eventually_on A).and (eventually_on B'))))
  obtain ⟨E, Y, e, y, oe, oy, lt, lies, gen⟩ := exists_sections r c kc a (none _ (cf a)) cr oa' (mul_pos (by positivity : 0 < 7 * θ) h.pos)
  exact ⟨l, N, A, B', E, Y, a, e, h, o (cf a), o (cf e), y, by sites, by sites [oy S oa], lt, lies, gen⟩

include le in
theorem exists_fraction {B : Ω.Sub ι} (b : C B) (d : 0 < δ) (p : 0 < ε) : ∃ E, C E ∧ rk E < 1 ∧ ∀ (k' : SubField Ω) (σ : PartialFieldEmb F Ω), k'.Rich →
    KeepsHulls k k' σ → ∀ X, k' X → δ ≤ exc ⊤ (X.relImage (σ B)) → Into k' ε (sys ⊤ (X.relImage (σ B))) (sys ⊤ (σ E)) := by
  obtain ⟨η, η0, η1, small⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ 16 * η ≤ ε :=
    ⟨min (1 / 2) (ε / 16), by positivity, min_le_left .., by linarith [min_le_right (1 / 2) (ε / 16)]⟩
  obtain ⟨Φ, Q, f, q, q0, i, back⟩ := exists_pack r B
  have b₁ := C.relImage (kc f) b
  obtain ⟨l, N, A, B', E, Y, a, e, h⟩ := exists_layers r s c kc cf none b₁ (θ := η * (δ * rk Q) / 7) (by positivity)
  refine ⟨E, e, h.lt_one, fun k' σ r' keeps X x big => ?_⟩
  replace i : Indep (σ Q) (σ B) := σ.toPPoint.indep (le q) (cf b) i
  wlog j : Indep (σ Q) X generalizing X with H
  · obtain ⟨g, f, j⟩ := exists_perm_indep i X
    have e : sys ⊤ ((perm g X).relImage (σ B)) = sys ⊤ (X.relImage (σ B)) := .trans (by simp [f]) (sys_perm g ..)
    exact e ▸ H _ (k'.perm_mem g x) (by rwa [← Sys.rank_sys, e, Sys.rank_sys]) j
  have eq : ((X ⊓ (σ Q).pow _).relComp (σ Φ).relSymm).relImage (σ (Φ.relImage B)) = X.relImage (σ B) ⊓ σ Q := by
    rw [relImage_relComp, relImage_relSymm, ← σ.map_relPreimage (le f) (cf b₁), back, σ.map_inf (cf b) (Class.pow _ (le q)), σ.map_pow (le q),
      relImage_inf_pow j.symm i.symm, pow_unit]
  obtain ⟨S, ok, oq⟩ : Indep (X.relImage (σ B)) (σ Q) := by sites
  have q' := keeps.mem q
  have main := (h.map r le keeps (cf a) (cf b₁) (cf e)).into r' (X := (X ⊓ (σ Q).pow _).relComp (σ Φ).relSymm)
    (Class.relComp _ (by in_class) (Class.relSymm _ (keeps.mem f))) q' (by positivity)
    (by rw [eq, excess_inf_self₂, ← top_inf_eq (σ Q), excess_inf_eq_mul_rk₂ (Class.top _) ok oq, σ.rk_eq (le q), mul_div_cancel₀ _ (by simp)]; gcongr) η0 η1
  rw [eq] at main
  rw [← into_mul_const_left q' fun z => q0.ne' (by rw [← σ.rk_eq (le q), z, rk_bot]), sys_mul (Class.top _) ok oq (Class.bot _), top_inf_eq, sup_bot_eq]
  exact ((into_congr (by ac_rfl)).trans main).mono (by linarith)

end SteinbergRankThree.Fractions
