import Gln.GaussianModel.SteinbergForms.Descent.Transport.CountableConstants
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {k K : Lin} [Tensor k] [Tensor K] {ι κ I : Type} [Finite ι] [Finite κ] (i : SitedFieldEmbedding k K) {N : K.Sub Unit} {X Y : K.Sub ι} {Γ : k.Sub ι} {ε δ : ℝ}

structure Semistable (N : K.Sub Unit) : Prop where
  pos : 0 < 1 - rk N
  le {ι : Type} [Finite ι] (C : k.Sub ι) : (1 - rk N) * rk C ≤ exc (i C) (N.pow ι)

def Absorbs (N : K.Sub Unit) (ε : ℝ) (X : K.Sub ι) : Prop := ∃ Γ, rk X - ε ≤ rk Γ ∧ exc (i Γ) (X ⊔ N.pow ι) ≤ ε * (1 - rk N)

variable {i}

theorem rk_sup_pow (h : Indep X N) : rk (X ⊔ N.pow ι) = rk (N.pow ι) + (1 - rk N) * rk X := by linarith [rk_sup_add_inf X (N.pow ι), rk_inf_pow h]

theorem excess_sup_pow₂ (x : Indep X N) (y : Indep Y N) : exc (X ⊔ N.pow ι) (Y ⊔ N.pow ι) = exc X Y * (1 - rk N) := by
  rw [exc, ← sup_sup_distrib_right, rk_sup_pow (x.sup_left y), rk_sup_pow y, exc]; ring

theorem inf_sup_pow (x : Indep X N) (y : Indep Y N) : X ⊓ Y ⊔ N.pow ι = (X ⊔ N.pow ι) ⊓ (Y ⊔ N.pow ι) := eq_of_le_of_rk_le (by order) <| by
  have := excess_sup_pow₂ x y
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_sup_pow x] at this; linarith [rk_sup_pow (x.inf_left y)]

theorem Semistable.rk_le (s : Semistable i N) (x : Indep X N) (h : exc (i Γ) (X ⊔ N.pow ι) ≤ ε * (1 - rk N)) : rk Γ ≤ rk X + ε := by
  have := (s.le Γ).trans (excess_triangle₄ _ (X ⊔ N.pow ι) _)
  rw [excess_of_ge₂ le_sup_right, rk_sup_pow x] at this; exact le_of_mul_le_mul_left (by linarith) s.pos

theorem Semistable.dist_le (s : Semistable i N) (x : Indep X N) (l : rk X - δ ≤ rk Γ) (h : exc (i Γ) (X ⊔ N.pow ι) ≤ ε * (1 - rk N)) :
    dist (i Γ ⊔ N.pow ι) (X ⊔ N.pow ι) ≤ (δ + 2 * ε) * (1 - rk N) := by
  have a := excess_sup_right_le (i Γ) (X ⊔ N.pow ι) (N.pow ι)
  have b := (mul_le_mul_of_nonneg_left l s.pos.le).trans (s.le Γ)
  rw [sup_right_idem] at a; rw [exc] at b; rw [dist_eq_two_mul_excess, rk_sup_pow x]; linarith

theorem map_pow_le (f : Mat ι κ) : (N.pow ι).map f ≤ N.pow κ := map_le_iff.2 fun x h => mem_pow.2 fun b => by
  convert sum_mem (t := (f.row b).support) fun j _ => zsmul_mem (mem_pow.1 h j) (f.row b j)
  simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum]

theorem comap_sup_pow (f : Mat κ ι) (x : Indep X N) : X.comap f ⊔ N.pow κ = (X ⊔ N.pow ι).comap f := by
  refine eq_of_le_of_rk_le (sup_le (comap_mono f le_sup_left) (map_le_iff.1 ((map_pow_le f).trans le_sup_right))) ?_
  have a := excess_sup_right_le ((⊤ : K.Sub κ).map f) (X ⊔ N.pow ι) (N.pow ι)
  rw [sup_right_idem, excess_sup_pow₂ ((Apart N).map (Class.top _)) x] at a
  rw [rk_sup_pow ((Apart N).comap x), rk_comap, rk_comap, rk_pow]; linarith

theorem Absorbs.near (h : Absorbs i N δ Y) (x : Indep X N) (y : Indep Y N) (l : δ + dist X Y ≤ ε) : Absorbs i N ε X := h.imp fun Γ ⟨a, b⟩ =>
  ⟨by linarith [le_of_abs_le (abs_rk_sub_le X Y)], by
    have := sub_nonneg.2 (rk_le_one N)
    grw [excess_triangle₄ _ (Y ⊔ N.pow ι), b, excess_sup_pow₂ y x, excess_le_dist₂ Y X, dist_comm, ← add_mul, l]⟩

section
variable {l : Filter (K.Sub Unit)} (stable : ∀ᶠ N in l, Semistable i N) (indep : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∀ᶠ N in l, Indep X N)

def absorbed : Class K where
  Mem X := ∀ ε > 0, ∀ᶠ N in l, Absorbs i N ε X
  top ε pos := stable.mono fun N s => ⟨⊤, by simp [pos.le], by simp [(mul_pos pos s.pos).le]⟩
  inf {ι _ X Y} p q ε pos := by
    filter_upwards [p (ε / 4) (by positivity), q (ε / 4) (by positivity), stable, indep X, indep Y] with N ⟨Γ, a, b⟩ ⟨Δ, c, d⟩ s x y
    have := s.rk_le (Γ := Γ ⊔ Δ) (ε := ε / 2) (x.sup_left y) (by grw [Hom.map_sup, sup_sup_distrib_right, excess_sup_sup, b, d]; linarith)
    exact ⟨Γ ⊓ Δ, by linarith [rk_sup_add_inf X Y, rk_sup_add_inf Γ Δ], by grw [Hom.map_inf, inf_sup_pow x y, excess_inf_inf, b, d]; linarith [mul_pos pos s.pos]⟩
  map {ι κ _ _ f X} p ε pos := by
    filter_upwards [p (ε / 2) (by positivity), stable, indep X, indep (Lin.Sub.ker f)] with N ⟨Γ, a, b⟩ s x y
    have := s.rk_le (Γ := Γ ⊓ .ker f) (ε := ε / 2) (x.inf_left y) (by grw [Hom.map_inf, inf_sup_pow x y, excess_inf_inf, b, excess_eq_zero₂.2 (by simp), add_zero])
    refine ⟨Γ.map f, by linarith [rk_exact f X, rk_exact f Γ], ?_⟩
    grw [Hom.map_map, ← map_pow_le f, ← Lin.Sub.map_sup, excess_map_le₃, b]; linarith [mul_pos pos s.pos]
  comap {ι κ _ _ f X} p ε pos := by
    filter_upwards [p (ε / 2) (by positivity), stable, indep X, indep (Lin.Sub.map f ⊤)] with N ⟨Γ, a, b⟩ s x y
    have := s.rk_le (Γ := .map f ⊤ ⊔ Γ) (ε := ε / 2) (y.sup_left x) (by grw [Hom.map_sup, sup_assoc, excess_sup_sup, b]; simp)
    refine ⟨Γ.comap f, by simp only [rk_comap, exc]; linarith, ?_⟩
    grw [Hom.map_comap, comap_sup_pow f x, excess_comap_le₄, b]; linarith [mul_pos pos s.pos]

theorem closed_absorbed : (absorbed stable indep).Closed := fun _ _ => closure_subset_iff_isClosed.1 fun X h ε pos => by
  obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos pos)
  filter_upwards [y _ (half_pos pos), indep X, indep Y] with N h x y using h.near x y (by linarith)

theorem absorbed_const (Γ : k.Sub ι) : absorbed stable indep (i Γ) := fun _ pos =>
  stable.mono fun _ s => ⟨Γ, by simp [pos.le], (excess_eq_zero₂.2 le_sup_left).trans_le (mul_pos pos s.pos).le⟩

end

variable [Complete k] [IsRich k] {𝒰 : Ultrafilter I} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)} (diag : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), e (i X) = ulim 𝒰 fun _ => X)
include diag

theorem plain_of_absorbs {P : Set Site} (p : P.Infinite) (o : On Pᶜ X) (h : ∀ ε > 0, ∃ N, Semistable i N ∧ Indep X N ∧ Absorbs i N ε X) :
    plain (e.comp i) (On Pᶜ) P (e X) := closed_plain.of_dist fun ε pos => by
  obtain ⟨t, t1, big⟩ : ∃ t ≥ 1, Nat.card ι + ε ≤ t * (ε / 4) := ⟨4 + 4 * Nat.card ι / ε, by linarith [show 0 ≤ 4 * Nat.card ι / ε by positivity], by field_simp; linarith⟩
  have t0 : 0 < t := by positivity
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (10 * t)
  have δ1 := le_mul_of_one_le_left δ0.le t1
  obtain ⟨N, s, ind, Γ, a, b⟩ := h δ δ0
  obtain ⟨S, T, cS, cT, d, oS, oT⟩ := ind.exists_countable
  obtain ⟨c, off⟩ := exists_cancel (E' := e N) (E := ⊤) (lt_top_iff_ne_top.2 fun h => s.pos.ne' (by rw [← e.rk_eq, h]; simp)) cT (e.on oT) (On _).top cS
  obtain ⟨x, _, ox, ex⟩ := exists_ultralimit_on (e.on (On.inter oS o))
  obtain ⟨y, _, oy, ey⟩ := exists_ultralimit_on (e.on ((On T).pow (κ := ι) oT))
  let Q := (plain (e.comp i) (On (S ∩ Pᶜ)) (T ∪ c.new)).preimage (e.comp i).toHom ⊓ On (S ∪ T)
  let f (Δ : {Δ : k.Sub ι // Q Δ}) := rk Δ.1 + t * exc Γ Δ.1
  have : Nonempty {Δ : k.Sub ι // Q Δ} := ⟨⊤, Q.top⟩
  obtain ⟨⟨Δ, m⟩, min⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf f) (mul_pos δ0 s.pos))
  replace min (Δ') (q : Q Δ') : rk Δ + t * exc Γ Δ < rk Δ' + t * exc Γ Δ' + δ * (1 - rk N) := min.trans_le <| add_le_add_left
    (ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (rk_nonneg _) (mul_nonneg t0.le (exc_nonneg ..))⟩ ⟨Δ', q⟩) _
  have h₁ : exc Γ Δ ≤ ε / 4 := le_of_mul_le_mul_left (by
    have := min ⊤ Q.top
    rw [excess_eq_zero₂.2 le_top, rk_top] at this; linarith [mul_nonneg δ0.le (rk_nonneg N), rk_nonneg Δ]) t0
  have lim (Δ) : Tendsto (fun n => exc Δ (x n ⊔ y n)) 𝒰 (𝓝 (exc (i Δ) (X ⊔ N.pow ι))) := by
    rw [← e.excess_hom_eq, diag, Hom.map_sup, ← ex, ← ey, ← ultralimit_sup]; exact tendsto_exc_ultralimit 𝒰 (fun _ => Δ) fun n => x n ⊔ y n
  have h₂ := le_of_tendsto_of_tendsto' (lim Δ) (((lim Γ).const_mul t).add_const (δ * (1 - rk N))) fun n => by
    have := min (Δ ⊓ (x n ⊔ y n)) (Q.inf m (Q.sup ⟨plain_const (ox n), On.inl (On.mono (ox n) Set.inter_subset_left)⟩
      ⟨plain_of_on ((e.comp i).on (On.inl (oy n))), On.inr (oy n)⟩))
    linear_combination this.le + t * excess_inf_le₂ Γ Δ (x n ⊔ y n) + excess_eq_rank_sub_rank_inf₂ Δ (x n ⊔ y n)
  have near := s.dist_le (Γ := Δ) (δ := δ + ε / 4) (ε := t * δ + δ) ind (by linarith only [a, h₁, rk_le_rk_add_excess Γ Δ]) (by linear_combination h₂ + t * b)
  have dc := c.disjoint
  obtain ⟨g, fix, into⟩ := exists_perm_into (S := S ∩ Pᶜ) (cS.mono Set.inter_subset_left) (cT.union c.countable) p (by clear * - d off; sites)
    (disjoint_compl_left.mono_left Set.inter_subset_right)
  refine ⟨_, plain_mono le_rfl into (plain_perm ((c.in_on.mono fun _ _ _ => plain_of_on).down (plain_of_on (On.inl (e.on oT))) m.1) g fun _ _ _ o =>
    (On.fixed o fix).symm ▸ On.mono o Set.inter_subset_right), ?_⟩
  rw [← On.fixed (e.on (On.inter oS o)) fix, Emb.dist_eq, dist_comm, c.dist_down_off ((e.comp i).on (On.mono m.2 (by clear * - dc off; sites)))
    (e.on (On.mono oS (by clear * - d off; sites)))]
  rw [← e.dist_eq, ← div_le_iff₀ s.pos] at near
  simpa [show (⊤ : (FieldUltrapower 𝒰 k).Sub Unit).pow ι = ⊤ by ext; simp] using near.trans_lt (show _ < ε by linarith only [small, δ1, pos])

end SteinbergForms.Descent.Transport
