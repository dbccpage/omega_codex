import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Points
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Plunnecke

noncomputable section
namespace FormsAsCovers.Summit.Square
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology FormsAsCovers.Powers FormsAsCovers.Powers.Points
open Grand.𝔸 Matrix Shtuka Grand.Count
open FormsAsCovers.Graph (base)
open FormsAsCovers.Cover.Model (IsRational)
open scoped NumberField Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {B : Base}

theorem exists_stretches (x : B.Point L n) : ∃ s : Stretches x, IsRational s.toPoint := by
  have : Countable (𝓞 (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨𝒲, i, α, all⟩ : ∃ (𝒲 : Ultrafilter ℕ) (i : ℕ → ℕ) (α : ℕ → Fin n → 𝓞 (Fld n)), ∀ {P : ℕ → _ → Prop},
      (∀ᶠ i in B.𝒰, ∀ᶠ α in directions (x.pt i).g, P i α) → ∀ᶠ ω in 𝒲, P (i ω) (intDir (α ω)) := by
    obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × (Fin n → 𝓞 (Fld n)))
    have : ((B.𝒰.toFilter.bind fun i => (directions (x.pt i).g).map (i, ·)).comap fun ω => ((e ω).1, intDir (e ω).2)).NeBot := comap_neBot fun U u => by
      obtain ⟨i, h⟩ := Eventually.exists (show ∀ᶠ i in B.𝒰, ∀ᶠ α in directions (x.pt i).g, (i, α) ∈ U from u)
      obtain ⟨α, h⟩ := Far.exists_int h
      exact (onto (i, α)).imp fun _ e => by rwa [e]
    obtain ⟨𝒲, le⟩ := @exists_ultrafilter_le _ _ this
    exact ⟨𝒲, (e · |>.1), (e · |>.2), fun {P} h => (tendsto_iff_comap.2 le).eventually (p := fun p : ℕ × _ => P p.1 p.2) (eventually_bind.2 h)⟩
  have index : Tendsto i 𝒲 B.𝒰 := fun U u => all (P := fun i _ => i ∈ U) (Eventually.mono u fun _ h => .of_forall fun _ => h)
  have lin := all (x.generic.isLinear.mono fun _ l => directions_isLinear l.stable)
  obtain ⟨S, fit⟩ : ∃ S : ℕ → Split n (base n), ∀ᶠ ω in 𝒲, (S ω).Fits (x.pt (i ω)).g (α ω ·) := by
    have h := (lin.and (all (.of_forall fun i => directions_site_ne (x.pt i).g (t := Pi.single 0 1) (by simp)))).mono fun ω h =>
      exists_fits (α := (α ω ·)) h.1.mem fun z => h.2 (by simp [FarPoint.site, intDir, show ∀ j, (α ω j : Fld n) = 0 from congrFun z])
    have := h.exists.choose_spec.nonempty
    exact skolem.1 h
  have far := ((tendsto_lattice _).comp x.tendsto).comp index
  have long ω := (tendsto_mul_distant (inv_mem (show standard n B (i ω) ∈ _ from shrink_mem _))).comp (tendsto_standard (B := B))
  let γ (ω j : ℕ) : FarPoint n := ⟨(x.pt (i ω)).g * (S ω).gl ((standard n B (i ω))⁻¹ * standard n B j), intDir (α ω)⟩
  have count t {ε} (p : 0 < ε) : ∀ᶠ ω in 𝒲, ∀ᶠ j in B.𝒰,
      jointCount (matrices L) t (γ ω j) ((rankOne L n B).pt j) ≤ t.value x.generic.const (joint x.generic.model (rankOne L n B).generic.model) + ε := by
    filter_upwards [fit, (far.prodMk (tendsto_standard.comp index)).eventually (eventually_jointCount_le (matrices L) t (half_pos p)),
      all ((x.generic.isLinear.and ((tendsto_jointCount x (rankOne L n B) t).eventually_lt_const (lt_add_of_pos_right _ (half_pos p)))).mono fun i h =>
        (lineOpen_jointCount _ t (x.pt i).g _ _).eventually h.1.mem h.2)] with ω fit le lt
    filter_upwards [(long ω).eventually (le _ _ fit)] with j le
    simp only [Function.comp_apply, mul_inv_cancel_left] at le
    exact le.trans ((add_le_add_left lt.le _).trans_eq (by ring))
  have recede : Tendsto (fun p => (γ p.1 p.2).g) (𝒲.toFilter.curry B.𝒰) (recedingFilter n) := fun U u => eventually_curry_iff.2 <|
    (far.eventually (Split.eventually_recedingFilter u)).mono fun ω h => (tendsto_distant.1 (long ω)).1.eventually (h (S ω))
  have linear : ∀ᶠ p in 𝒲.toFilter.curry B.𝒰, (γ p.1 p.2).IsLinear := eventually_curry_iff.2 <|
    (fit.and lin).mono fun ω h => (tendsto_distant.1 (long ω)).2.mono fun _ => h.1.isLinear h.2
  refine ⟨⟨𝒲, ?_, γ, (tendsto_generic_iff _).2 ⟨recede, linear, fun K k => eventually_curry_iff.2 ?_, fun t ε p => ?_⟩, fun U u => eventually_curry_iff.2 ?_,
    fit.mono fun ω fit => ?_, fit.mono fun _ fit => ⟨_, _, _, fit, fun _ => rfl⟩, count⟩, fun _ _ => ⟨_, rfl⟩⟩
  · rw [← Nat.cofinite_eq_atTop, le_cofinite_iff_eventually_ne]
    exact fun a => ((index.mono_right B.le_atTop).eventually_ne_atTop (i a)).mono fun _ => mt (congrArg i)
  · filter_upwards [fit, all (.of_forall fun i => directions_injOn (x.pt i).g (finite_address (x.pt i).g ((k.add k.neg).insert 0)))] with ω fit inj
    refine .of_forall fun j s a t b e => sub_eq_zero.1 ?_
    rw [← sub_eq_zero, ← FarPoint.site_sub] at e
    obtain ⟨c, sum, -⟩ := exists_coord (m := base n) rfl
    have ker : (S ω).P *ᵥ (s - t) = 0 := c.map_eq_zero_iff.1 <| by
      refine (sum _).trans (Eq.trans (b := ∑ l, (s - t) l * (α ω l : Fld n)) ?_ ((embeddingInAlgebraicClosure₂ n).injective (by simpa [FarPoint.site, γ, intDir] using e)))
      simp only [← congrFun fit.dir, mulVec, vecMul, dotProduct, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Rat.cast_mul, map_apply]; ring)
    have same : address (γ ω j).g (s - t) = address (x.pt (i ω)).g (s - t) := by rw [Split.address_gl, ker]; simp
    refine inj (.inr ?_) (.inl (map_zero _)) (e.trans (by simp [FarPoint.site]))
    rw [← same, map_sub, sub_eq_add_neg]; exact Set.add_mem_add a (Set.neg_mem_neg.2 b)
  · filter_upwards [((tendsto_leastCount (matrices L) t).comp (tendsto_stableRecedingFilter.2 ⟨recede, linear.mono fun _ l => l.stable⟩)).eventually_const_le (sub_lt_self _ (half_pos p)),
      (eventually_curry_iff (p := fun p => jointCount _ _ (γ p.1 p.2) ((rankOne L n B).pt p.2) ≤ _)).2 (count (t.relabel .inl fun _ => (·, 0)) (half_pos p))] with q lo hi
    change (γ q.1 q.2).count _ t ≤ t.value x.generic.const x.generic.model + _ at hi
    rw [x.generic.isGeneric t] at hi
    dsimp only [Function.comp] at lo; linarith
  · refine ((x.density.comp index).eventually_mem u).mono fun ω h => .of_forall fun j => Set.mem_of_eq_of_mem ?_ h
    have := (density_pos (x.pt (i ω)).g).ne'
    simp only [γ, density_mul, Split.density_gl, density_inv, show absDet (standard n B (i ω)) = (density _)⁻¹ from (inv_inv _).symm, density_standard]
    simp [Real.log_mul, this]; ring
  · obtain ⟨r, f, e⟩ := (S ω).exists_relabel (matrices L) (x.pt (i ω)).g (onePoint (standard n B (i ω)))
    refine ⟨r, f, fun j => ?_⟩
    simpa only [fit.embedding_unitDir_vecMul, mul_inv_cancel_left] using! e ((standard n B (i ω))⁻¹ * standard n B j)

open Joint Canonical in
theorem isDet_toPoint {x : B.Point L n} (h : IsExact x) (s : Stretches x) : IsDet s.toPoint (rankOne L n s.toBase) := fun t => by
  have lim := tendsto_jointCount s.toPoint (rankOne L n s.toBase) t
  have left (i) : s.toPoint.pt i = s.pt i.unpair.1 i.unpair.2 := rfl
  have right (i) : (rankOne L n s.toBase).pt i = (rankOne L n B).pt i.unpair.2 := rfl
  simp only [left, right] at lim
  refine le_antisymm (le_of_forall_pos_le_add fun ε p => le_of_tendsto lim ?_) ?_
  · have := s.count t p
    rw [h.pair t] at this
    replace : ∀ᶠ q in s.𝒲.toFilter.curry B.𝒰, jointCount (matrices L) t (s.pt q.1 q.2) ((rankOne L n B).pt q.2) ≤ genericJoint (matrices L) t + ε := by
      rwa [eventually_curry_iff]
    exact (s.tendsto_unpair.eventually this :)
  have : ∀ᶠ q in s.𝒲.toFilter.curry B.𝒰, ∃ A, resGL n A = (s.pt q.1 q.2).g ∧ detGL n A = standard n B q.2 := by
    rw [eventually_curry_iff]
    filter_upwards [s.lattice] with ω ⟨j, α, S, fit, eq⟩
    refine .of_forall fun i => ?_
    obtain ⟨A, res, det⟩ := exists_stretch (h := (standard n B j)⁻¹ * standard n B i) fit (h.lattice j ▸ restrictScalarsGL_mem ..) (mul_mem (inv_mem (shrink_mem _)) (shrink_mem _))
    exact ⟨Canonical.lattice n B j * A, by rw [eq, map_mul, res, h.lattice], by rw [map_mul, det, detGL_lattice, mul_inv_cancel_left]⟩
  obtain ⟨A, e⟩ := (skolem (P := fun (i : ℕ) A => resGL n A = (s.pt i.unpair.1 i.unpair.2).g ∧ detGL n A = standard n B i.unpair.2)).1 (s.tendsto_unpair.eventually this :)
  have far : Tendsto A s.toBase.𝒰 (both n) := tendsto_comap_iff.2 <| (((Far.tendsto_lattice _).comp s.toPoint.tendsto).prodMk
    (tendsto_distant.1 (tendsto_standard (n := n) (B := s.toBase))).1).congr' (e.mono fun _ e => Prod.ext e.1.symm e.2.symm)
  refine le_of_tendsto_of_tendsto ((tendsto_leastJoint _ t).comp far) lim ?_
  filter_upwards [e, s.toPoint.tendsto.eventually (eventually_isLinear _)] with i ⟨res, det⟩ lin
  rw [left] at lin
  have least := leastJoint_le (matrices L) t (A i) ((linearAt_of_mem (restrictScalarsGL_mem n _)).le (res ▸ lin.2))
  rwa [res, det] at least

theorem above_toPoint {x : B.Point L n} (s : Stretches x) {𝒲 : Ultrafilter ℕ} (σ : SitedFieldEmbedding (Sht (matrices L) n) (FieldUltrapower 𝒲 (B.Field L))) (same : 𝒲 = s.𝒲)
    (e : ∀ X : Lin.Sub _ Unit, σ X = ulim 𝒲 fun ω => ulim B.𝒰 fun i => val X (s.pt ω i)) (X r) :
    Shtuka.above (udiag 𝒲 (B.Field L)).range (sysMap σ X) r ≤ Shtuka.above (s.toBase.base L) (sysMap s.toPoint.emb X) r := by
  subst same
  rw [show sysMap σ X = sysMap (s.iterate L) (sysMap s.toPoint.emb X) by rw [← X.sys_source]; simp only [sysMap_sys, e, s.iterate_emb]]
  refine div_le_div_of_nonneg_right (Powers.Cover.hull_map_le (s.iterate L) (fun C m => ?_) _ r.exp_nonneg) r.exp_nonneg
  obtain ⟨Z, rfl⟩ := s.toBase.base_iff.1 m
  refine (SitedFieldEmbedding.range_apply _).2 ⟨ulim B.𝒰 fun i => Z (B.ξ i), ?_⟩
  rw [s.iterate_ultralimit]; simp only [Nat.unpair_pair, ulim_const_eq_ultrapowerDiagonal]

structure _root_.FormsAsCovers.Summit.Total.Ground.IsFull (G : Total.Ground L n) : Prop where
  le {B : Base} (x : B.Point L n) (X r) : Shtuka.above (B.base L) (sysMap x.emb X) r ≤ Shtuka.above (G.B.base L) (sysMap G.x.emb X) r
  mem {ι : Type} [Finite ι] (Y : Lin.Sub _ ι) : G.B.base L (G.y.emb Y)

variable (L n) in
theorem _root_.FormsAsCovers.Summit.Total.Ground.exists_isFull : ∃ G : Total.Ground L n, G.IsFull := by
  obtain ⟨B, x, h⟩ := Canonical.exists_isExact L n
  obtain ⟨s, rat⟩ := exists_stretches x
  refine ⟨⟨_, _, _, rat, fun _ _ => ⟨_, rfl⟩, isDet_toPoint h s⟩, fun {B'} x' X r => ?_, base_rankOne⟩
  obtain ⟨p, same, spec⟩ := s.exists_dense
  let y := rankOne L n B
  have above : p.Above x' := fun Y => by
    obtain ⟨c, mem, le⟩ := Canonical.exists_twist x'
    refine ⟨_, base_rankOne (Sht.act _ c Y), by simp, fun X => ((spec X).2 Y).trans ?_⟩
    rw [Canonical.rk_emb_inf, Canonical.rk_emb_inf, IsGeneric.emb_act _ mem]
    exact Canonical.rk_le_of_value_le _ (show IsGeneric (matrices L) x.generic.const y.generic.model from y.generic.isGeneric) x'.generic.isGeneric
      ((rankOne L n B').generic.isGeneric.act mem) (fun t => (h.pair t).trans_le (le t)) X Y
  let G : Ground L n := ⟨B.Field L, (Kbar L).powConst B.𝒰, (Kbar L).powScaling B.𝒰, ⟨_, .id _, fun _ => rfl⟩, y.emb, y.emb_const, y.emb_flow⟩
  exact (G.above_le above X r).trans (above_toPoint s (G.generic p).emb same (spec · |>.1) X r)

end FormsAsCovers.Summit.Square
