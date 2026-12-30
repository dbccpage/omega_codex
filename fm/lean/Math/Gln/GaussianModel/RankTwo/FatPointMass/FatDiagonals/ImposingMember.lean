import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.TiltedHeightsCost
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.ConstantFormulas
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.KernelCopies
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A B C X Y Z R : Ω.Sub Unit} {S : Set Site} {ε δ Λ t : ℝ} {p : Pt k F}

structure Factor.IsHalf (e : Factor k F) : Prop where
  top : e.N = ⊤
  basis : Basis k e.g ⊤ e.A
  half : rk e.g = 1 / 2

def Factor.ideal (e : Factor k F) (p : Pt k F) : Ω.Sub Unit := e.pull p (p.part ⊓ e.A)

namespace Factor.IsHalf
variable {d e : Factor k F} (h : e.IsHalf)
include h

theorem le (o : On (e.T ∪ e.c.new)ᶜ Z) : Z ≤ Z ⊓ e.A ⊔ Z ⊓ e.g := by
  have ⟨_, _, _, _⟩ := e.facts
  rw [← Indep.inf_sup (by sites) (by sites)]; exact le_inf le_rfl (le_top.trans h.basis.span)

theorem sup_down (l : Z ≤ N) (o : On (e.T ∪ e.c.new)ᶜ Z) (x : On e.c.newᶜ X) (n : On e.c.newᶜ N) :
    Z ⊔ e.c.down (X ⊔ N ⊓ e.A) = e.c.down (X ⊔ (Z ⊔ N ⊓ e.A)) := by
  have ⟨_, _, _, _⟩ := e.facts
  have := (h.le o).trans (sup_le_sup_right (inf_le_inf_right _ l) _)
  rw [← e.down_sup (by sites) o]; congr 1; order

theorem excess_sup_ideal_eq_two_mul (t : p.Tight) (off : Disjoint p.sites (e.T ∪ e.c.new)) (o : On (e.T ∪ e.c.new)ᶜ R) :
    exc p.part (R ⊔ e.ideal p) = 2 * exc p.part (R ⊔ (p.value ⊤ e.A ⊔ e.A)) := by
  have ⟨_, _, _, _⟩ := e.facts
  have a := e.rank_mul_excess_down (X := p.part) (Y := R ⊓ e.g ⊔ (p.value ⊤ e.A ⊔ p.part ⊓ e.A)) (by apart) (by apart)
  rw [e.down_sup (by apart) o, e.c.down_off (by apart), h.half] at a
  have b := e.rank_mul_excess_down (X := p.part) (Y := p.value ⊤ e.A ⊔ (R ⊓ p.part ⊔ p.part ⊓ e.A)) (by apart) (by apart)
  have l := (t k.top e.A).trans inf_le_left
  have u : e.ideal p ≤ p.part := (e.c.down_mono (sup_le (h.top ▸ l) inf_le_left)).trans (e.c.down_off (by apart)).le
  rw [← h.sup_down inf_le_right (by apart) (by apart) (by apart), e.c.down_off (by apart), h.half] at b
  have k := Degree.kernel_mul (S := e.Tᶜ) (N := p.part) (A := R) (by apart) (by sites) (Class.top _) (by sites : On e.Tᶜᶜ e.A)
  have s := h.le (Z := p.part) (by apart)
  rw [inf_top_eq, inf_top_eq] at k
  rw [← Hulls.excess_inf_self₂, sup_comm R, sup_inf_assoc_of_le _ u, sup_comm, ← Hulls.excess_inf_self₂ _ (R ⊔ _), sup_left_comm, sup_inf_assoc_of_le _ l, inf_comm (R ⊔ _), k]
  simp only [ideal, pull, h.top, top_inf_eq, inf_comm p.part R] at b ⊢
  rw [exc.eq_1 (_ ⊓ _), show p.part ⊓ e.g ⊔ (p.value ⊤ e.A ⊔ (R ⊓ p.part ⊔ p.part ⊓ e.A)) = p.part ⊔ (p.value ⊤ e.A ⊔ (R ⊓ p.part ⊔ p.part ⊓ e.A)) by order, ← exc] at b
  linarith

theorem drift_le (t : p.Tight) (x : p.Gen ε (sys ⊤ e.A)) (one : p.Gen ε 1) (off : Disjoint p.sites (e.T ∪ e.c.new)) :
    drift p e.A + exc p.part (p.value ⊤ e.A ⊔ e.A) ≤ (1 / 2 + 3 * ε) * p.mass := by
  have ⟨_, _, _, _⟩ := e.facts
  have a := (x.bounds k.top le_rfl).1
  have b := excess_mono₃ (le_refl p.part) (sup_le_sup_left (inf_le_right (a := p.part) (b := e.A)) (p.value ⊤ e.A))
  rw [← h.basis.rk, h.half, inf_top_eq] at a
  rw [Cut.excess_sup_of_le₄ inf_le_left] at b
  linarith [le_of_abs_le (abs_drift_le t x one (by sites)), mul_nonneg x.nonneg p.mass_pos.le]

theorem approximate (tight : p.Tight) (z : p.Holds S Z) (one : p.Gen ε 1)
    (gen : ∀ X ∈ [sys d.N d.A, sys ⊤ e.A, sys d.N d.A * sys ⊤ e.A], p.Gen ε X ∧ p.Preserves ε S Z X) (b : Basis k d.g d.N d.A) (m : k X) (l : X ≤ d.N)
    (o₁ : Disjoint (p.sites ∪ S) (e.T ∪ e.c.new)) (o₂ : Disjoint (p.sites ∪ S ∪ e.T ∪ e.c.new) (d.T ∪ d.c.new)) (o : On (d.T ∪ e.T) X)
    (near : exc X (d.A ⊔ e.A) + exc (d.N ⊓ e.A) (d.A ⊔ X) ≤ δ * exc d.N d.A) : letI K := p.value ⊤ ⊥ ⊔ Z
    letI K' := K ⊔ e.c.down (p.value ⊤ ⊥ ⊔ (d.pull p (p.part ⊓ X) ⊔ p.part ⊓ e.A))
    dist (K ⊔ e.ideal p) K' ≤ 4 * δ * exc p.part K + (4 * δ + 58) * ε * p.mass ∧ ∀ (H : Height k F) {Λ t}, Bdl (H.emb e.A) → ht (H.emb e.A) ≤ t → t ≤ Λ →
      cost H Λ K' ≤ 2 * (cost H Λ (p.value d.N d.A ⊔ Z ⊓ d.N) / exc d.N d.A + Λ * (ε * p.mass) + 2 * cost H Λ K + exc p.part K * t) := by
  have ⟨_, _, _, _⟩ := e.facts
  have ⟨_, _, _, _⟩ := d.facts
  have ⟨c, _, _, le⟩ := z
  simp only [List.forall_mem_cons] at gen
  obtain ⟨g₁, g₂, g₃, -⟩ := gen
  have f : d.Fits p (S ∪ e.T) (p.part ⊓ X) := ⟨tight, c.union e.countable, by sites, by apart, by member p, inf_le_inf_left _ l⟩
  have ⟨_, on, _, _⟩ := f.holds
  have z' : p.Holds (S ∪ e.T) Z := ⟨f.2, by sites, z.mem, le⟩
  have one' := f.value_le
  have lK := sup_le ((tight k.top ⊥).trans inf_le_left) le
  have move {μ} (pos : 0 < μ) : dist (Z ⊔ d.pull p (p.part ⊓ X)) (d.pull (z.divide pos) (p.part ⊓ X)) ≤ _ :=
    f.dist_divide z' (fun _ _ _ x y _ _ _ => g₁.2 x y (by sites) (by sites) (by sites)) b pos
  unfold Factor.sites at on
  rw [← sup_assoc _ (d.pull ..), ideal, pull.eq_1 e, h.top, h.sup_down lK (by apart) (by apart) (by apart), h.sup_down lK (by apart) (by apart) (by apart)]
  generalize d.pull p (p.part ⊓ X) = φ at *
  rw [show p.value ⊤ ⊥ ⊔ φ ⊔ (p.value ⊤ ⊥ ⊔ Z ⊔ p.part ⊓ e.A) = Z ⊔ φ ⊔ (p.value ⊤ ⊥ ⊔ Z ⊔ p.part ⊓ e.A) by order]
  have := d.mem_N; have := d.mem_A; have := e.mem_A; have mass := p.mass_pos
  refine ⟨?_, fun H Λ t bdl low price => ?_⟩
  · rw [show p.value ⊤ e.A ⊔ (p.value ⊤ ⊥ ⊔ Z ⊔ p.part ⊓ e.A) = p.value ⊤ e.A ⊔ Z ⊓ ⊤ ⊔ (p.value ⊤ ⊥ ⊔ Z ⊔ p.part ⊓ e.A) by order, dist_comm]
    refine le_of_mul_le_mul_left ((e.dist_down (by apart) (by apart)).trans ((dist_sup_sup ..).trans ?_)) e.rk_pos
    rw [dist_self, h.half]
    refine Degree.le_of_small (fun η => 2 * δ * exc p.part (p.value ⊤ ⊥ ⊔ Z) + (2 * δ + 29) * (ε + η) * p.mass) (fun η η0 => ?_) (by ring)
    have := one.nonneg; have := exc_nonneg p.part (p.value ⊤ ⊥ ⊔ Z)
    obtain ⟨μ, pos, eq⟩ : ∃ μ > 0, μ * p.mass = exc p.part (p.value ⊤ ⊥ ⊔ Z) + (ε + η) * p.mass := ⟨_, by positivity, div_mul_cancel₀ _ mass.ne'⟩
    have w : ε ≤ ε + η := by linarith
    have gen {X} (x : p.Gen ε X ∧ p.Preserves ε S Z X) := (x.1.weaken w).divide (one.weaken w) z (x.2.mono w) pos
      (by rw [eq, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)])
    have a := dist_value (tight.divide z pos) (gen g₁) (gen g₂) (gen g₃) b m l (by rw [z.divide_sites]; sites) (by rw [z.divide_sites]; sites)
      (by rw [z.divide_sites]; sites) near
    rw [z.divide_mass, show (2 * δ + 7 * (4 * (ε + η) / μ)) * (μ * p.mass) = 2 * δ * (μ * p.mass) + 28 * (ε + η) * p.mass by field_simp; ring, eq] at a
    have := (dist_triangle ..).trans (add_le_add (move pos) a)
    rw [z.divide_value] at this
    linarith [mul_pos η0 mass]
  have l := ((ht_nonneg bdl).trans low).trans price
  refine le_of_mul_le_mul_left ((cost_rank_mul_tiltedHeight_down_le H l e (by member p) (by apart)).trans ((cost_tiltedHeight_sup_le H l (by member p) (by member p)).trans ?_)) e.rk_pos
  have a := cost_tiltedHeight_sup_inf_subbundle_le H l (A := p.value ⊤ ⊥ ⊔ Z) (S := p.sites ∪ S) p.part_mem (by member p) e.mem_A lK bdl low price (by apart) (by apart) (by sites)
  have u := (cost_rank_mul_tiltedHeight_down_le H l d (X := p.value d.N d.A ⊔ Z ⊓ d.N ⊔ p.part ⊓ X) (by member p) (by apart)).trans (cost_tiltedHeight_sup_le H l (by member p) (by member p))
  have v := cost_tiltedHeight_le_add_mul_dist H l (X := Z ⊔ φ) (Y := d.pull (z.divide one_pos) (p.part ⊓ X)) (by member p) ((d.mem_c.mono p.le).down (Class.bot _) (by rw [z.divide_value]; member p))
  rw [cost_tiltedHeight_const H l (k.inf p.part_mem m), add_zero, b.rk, ← le_div_iff₀' d.pos] at u
  grw [move] at v
  rw [pull, z.divide_value] at v
  rw [h.half]
  linarith

end Factor.IsHalf

theorem excess_le_add_drift (t : p.Tight) (x : p.Gen ε (sys N A)) (y : p.Gen ε (sys ⊤ B)) (z : p.Gen ε (sys N A * sys ⊤ B)) (c : k C) (l : C ≤ N) (s : S.Countable)
    (d : Disjoint p.sites S) (n : On (p.sites ∪ S)ᶜ N) (a : On (p.sites ∪ S)ᶜ A) (o : On S B) (o' : On p.sitesᶜ C) :
    exc (p.part ⊓ C) (p.value N A ⊔ B) ≤ p.mass * exc C (A ⊔ B) + (5 * ε * p.mass + drift p B) * exc N A := by
  obtain ⟨b, u, _⟩ := p.exists_basis x.source x.kernel (p.countable.union s)
  rw [Cut.sys_mul (by sites), inf_top_eq] at z
  have rank : exc N (A ⊔ B) = exc N A * exc ⊤ B := by rw [← Cut.excess_inf_sup_of_indep (by sites), inf_top_eq]
  have l₁ := p.value_mono x.source x.kernel x.source z.kernel (by sites) (by sites) le_rfl (by order)
  have l₂ := p.value_le y.source y.kernel x.source x.kernel u.le
  rw [top_inf_eq, sup_comm] at l₂
  have b₁ := (z.bounds c l).1
  have b₂ := (z.bounds x.source le_rfl).2
  have b₃ := (y.bounds k.top le_rfl).1
  have b₄ := x.spans x.source u.mem le_rfl u.le u.span
  have e₁ := (excess_triangle₄ (p.part ⊓ N) (p.value N A ⊔ p.part ⊓ b) (p.value N A ⊔ p.value ⊤ B ⊓ b)).trans (add_le_add b₄ (excess_sup_sup ..))
  have e₂ := excess_triangle₄ (p.part ⊓ C) (p.value N (A ⊔ B)) (p.value N A ⊔ B)
  have e₃ := (excess_triangle₄ (p.value N (A ⊔ B)) (p.value N A ⊔ p.value ⊤ B ⊓ b) (p.value N A ⊔ B)).trans (add_le_add le_rfl (excess_sup_le₂ ..))
  have e₄ : exc (p.value ⊤ B ⊓ b) (p.value N A ⊔ B) ≤ rk b * drift p B := excess_tensor_le (by apart) (by apart) le_rfl <| by
    rw [Indep.sup_inf (by apart) (by apart)]; exact sup_le_sup (p.value_one_le x.source x.kernel u.le) inf_le_left
  rw [excess_self₃, exc_inf_inf_of_indep (X := p.part) (a := b) (by apart) (by apart), excess_of_ge₂ ((sup_le l₁ l₂).trans (t x.source _)), u.rk] at e₁
  rw [excess_of_ge₂ (sup_le l₁ l₂), excess_eq_zero₂.2 le_sup_left] at e₃
  rw [excess_of_ge₂ (t x.source _)] at b₂
  rw [rank] at b₁ b₂; rw [inf_top_eq] at b₃; rw [u.rk] at e₄
  have := x.pos; have := p.mass_pos; have := x.nonneg
  linear_combination e₁ + e₂ + e₃ + e₄ + b₁ + b₂ + exc N A * b₃ + 3 * ε * p.mass * exc N A * (excess_le_rk₂ ⊤ B).trans (rk_le_one _)

theorem excess_le_of_two_copies {g : Perm Site} {t : ℕ} {α θ : ℝ} (z : p.Holds S Z) (fix : ∀ s ∉ S ∪ g '' S, g s = s) (d : Disjoint S (g '' S))
    (d' : Disjoint p.sites (S ∪ g '' S)) (c : k C) (l : C ≤ N) (n : On (S ∪ g '' S)ᶜ N) (a : On (S ∪ g '' S)ᶜ A) (b : On (S ∪ g '' S)ᶜ B) (o : On p.sitesᶜ C)
    (h : ∀ D, k D → D ≤ N → On (p.sites ∪ S)ᶜ D → exc D (A ⊔ B) = exc C (A ⊔ B) → exc (p.part ⊓ D) (p.value N A ⊔ Z ⊓ N ⊔ B) ≤ α)
    (lt : exc (p.part ⊓ N) (p.value N A ⊔ Z ⊓ N ⊔ B) < t * θ) : exc (p.part ⊓ C) (p.value N A ⊔ (Z ⊔ perm g Z) ⊓ N ⊔ B) ≤ t * α + θ := by
  obtain ⟨U, u, _, _, _, _⟩ := Site.exists_large (p := fun U => On U N ∧ On U A ∧ On U B ∧ On U C) (by simp [eventually_on])
  have := z.on
  have := (z.copy fun s m => fix s (Set.disjoint_left.1 d' m)).on
  generalize g '' S = S' at *
  obtain ⟨R, r, _, _, _, _, _⟩ : ∃ R : Set Site, R.Countable ∧ p.sites ⊆ R ∧ On R N ∧ On R A ∧ On R B ∧ Disjoint R (S ∪ S') :=
    ⟨p.sites ∪ U \ (S ∪ S'), p.countable.union (u.mono Set.sdiff_subset), by and_intros <;> sites⟩
  have f (s) (m : s ∈ R) := fix s (Set.disjoint_left.1 ‹_› m)
  have e : perm g (p.value N A ⊔ Z ⊓ N ⊔ B) = p.value N A ⊔ perm g Z ⊓ N ⊔ B := by
    simp [On.fixed (by apart : On R (p.value N A)) f, On.fixed ‹On R N› f, On.fixed ‹On R B› f]
  refine (excess_mono₃ le_rfl ?_).trans ((excess_sup_perm_le r f ⟨S, by apart, by rw [e]; generalize perm g Z = Z' at *; apart⟩ (by apart) (inf_le_inf_left _ l) lt).trans ?_)
  · rw [e]; order
  gcongr
  have u' : (U \ R).Countable := u.mono Set.sdiff_subset
  obtain ⟨j, off⟩ := Site.exists_disjoint u' (r.union z.1)
  obtain ⟨j', f, e⟩ := Site.exists_glue₂ r u' 1 j Set.disjoint_sdiff_right (by simpa using off.mono_left Set.subset_union_left)
  have on := On.image (by sites : On (R \ p.sites ∪ U \ R) C) j'
  rw [Set.image_union, Set.image_congr e, Set.EqOn.image_eq_self fun s m => f s m.1] at on
  have := h _ (k.perm_mem j' c) (On.fixed ‹On R N› f ▸ (perm j').mono l)
  rw [← excessOver₂_perm_left r f, Hom.map_inf, On.fixed (by apart : On R p.part) f]
  rw [← excess_perm₂ j' C, On.fixed (by sites : On R (A ⊔ B)) f] at this
  generalize perm j' C = D, j '' (U \ R) = W at *
  rw [(IndepOver.symm ⟨S, by apart, by apart⟩).excOver_eq r]
  exact this (by sites) rfl

end RankTwoForms.Diagonals
