import Gln.GaussianModel.Varieties.CycleClasses.Reindex
import Gln.GaussianModel.Varieties.CycleClasses.Ideal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Weil
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function GaussianVarieties.Class GaussianVarieties.Class.Family TensorProduct CategoryTheory

variable {F R α β M : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] [Fintype β] {X Y : Variety Qbar} [e : Embedded X S]
  [e' : Embedded Y T] {γ : Germs F R} {f : Map X Y} [f.Linear]

variable (α β M f) in
structure Fold where
  π : S.ι → T.ι
  θ : β ≃ α
  upper : M → S.Mark
  lower : M → T.Mark
  onto : Surjective π
  inj : Injective upper
  deg (g) : f.deg (e'.degree g) = e.degree (g ∘ π)
  units (n : ℕ) : S.units n = T.units n ∘ π
  vol (n) : T.volAt n = S.volAt n
  ring : Injective f.ring
  forms (g) : X.deg (f.deg g) ≤ (Y.deg g).map f.alg.toLinearMap
  axes (n : ℕ) (j) : ∃ k, f.ring ((e'.axes (T.units n)).val k) = (e.axes (S.units n)).val j
  marks (m) {n : ℕ} {g a} : 0 < n → a ∈ Y.deg g → (f.ring a ∈ ((upper m).ideal (S.units n)).map e.reduce ↔ a ∈ ((lower m).ideal (T.units n)).map e'.reduce)

theorem follows_sep {W : Problem S F α} {g P} (h : Follows (X := X) γ g W P) {s : Set S.Mark} (l : ∀ c ∈ W, c.1 ∈ s) :
    Follows (X := X) γ g W fun i => {c ∈ P i | c.1 ∈ s} := by
  have mem (c) (m : c ∈ W) := (h.mem c m).imp fun _ => And.imp_right (·.mono fun _ k => And.intro k (l c m))
  refine ⟨fun i => (h.finite i).sep _, mem, fun j o => tendsto_order.2 ⟨fun b k => ((h.tendsto j o).eventually_const_lt k).mono fun i k => ?_, fun b k => ?_⟩, h.defect⟩
  · exact k.trans_le (div_le_div_of_nonneg_right (dim_le_of_injective _ (exists_injective X _ (h.finite i) (Set.sep_subset ..)).choose_spec _) (γ.volAt_pos S i).le)
  obtain ⟨t, k⟩ := ((γ.tendsto_dim_part W _).eventually_lt_const k).exists
  choose x a b using fun c : t => mem _ c.1.2
  rw [Problem.part, Set.image_eq_range] at k
  filter_upwards [(γ.tendsto_dim (fun c : t => c.1.1.1) (·.1.1.2) x a _).eventually_lt_const k, eventually_all.2 b] with i k m
  exact (div_le_div_of_nonneg_right ((dim_rep _ ((h.finite i).sep _) j).trans_le (realModuleDim_mono (Problem.sol_anti (Set.range_subset_iff.2 m)))) (γ.volAt_pos S i).le).trans_lt k

namespace Fold
variable (m : Fold α β M f)

def up {F : Type} (K : Set (M × (α → F))) : Problem S F β := Prod.map m.upper (· ∘ m.θ) '' K
def down {F : Type} (K : Set (M × (α → F))) : Problem T F α := Prod.map m.lower id '' K

omit [Fintype α] [Fintype β] in
include m in
theorem deg_unit (n) : f.deg (e'.unit (T.units n)) = e.unit (S.units n) := m.units n ▸ m.deg _

omit [Fintype α] [Fintype β] in
include m in
theorem injective_deg : Injective f.deg := e'.degree.surjective.forall₂.2 fun a b h => congrArg _ (m.onto.injective_comp_right (by simpa [m.deg] using h))

theorem exists_ring : ∃ Φ : R ⊗[Qbar] T.Ring →ₗ[R] R ⊗[Qbar] S.Ring, Injective Φ ∧ (∀ z a, Φ (z * 1 ⊗ₜ toRing Y a) = Φ z * 1 ⊗ₜ toRing X (f.ring a)) ∧
    ∀ n > 0, ∀ (K : Set (M × (α → R))) d, SetLike.coe ((m.up K).sol (S.units n) (d ∘ m.π)) = (Φ ∘ · ∘ m.θ) '' (m.down K).sol (T.units n) d := by
  obtain ⟨φ, h⟩ : ∃ φ : T.Ring →ₐ[Qbar] S.Ring, ∀ a, φ (toRing Y a) = toRing X (f.ring a) := ⟨((toRing X).toAlgHom.comp f.alg).comp (toRing Y).symm.toAlgHom, by simp⟩
  let Φ := φ.toLinearMap.baseChange R
  have mul (x y) : Φ (x * y) = Φ x * Φ y := map_mul (Algebra.TensorProduct.map (.id Qbar R) φ) x y
  have slice (l z) : Marked.slice l (Φ z) = φ (Marked.slice l z) := z.inductionOn (by simp [Φ]) fun _ _ a b => by simp only [map_add, a, b]
  have sec (d) : (S.sections (d ∘ m.π)).baseChange R = ((T.sections d).baseChange R).map Φ := by
    have : (S.sections (d ∘ m.π) : Set _) = φ '' T.sections d := by
      rw [← map_toRing (X := X), ← map_toRing (X := Y), ← m.deg, (m.forms _).antisymm (Submodule.map_le_iff_le_comap.2 fun _ => f.map_mem)]
      simp [Set.image_image, h]
    simp only [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe (TensorProduct.mk Qbar R S.Ring 1), Submodule.map_coe (TensorProduct.mk Qbar R T.Ring 1),
      this, Set.image_image]; rfl
  have mark {X S} [e : Embedded X S] (J : Ideal _) (a) : toRing X a ∈ J.map S.reduce ↔ a ∈ J.map e.reduce := by
    rw [Ideal.mem_map_iff_of_surjective _ e.surjective, Ideal.mem_map_iff_of_surjective S.reduce Ideal.Quotient.mk_surjective]
    exact exists_congr fun p => and_congr_right' (toRing_reduce (X := X) p ▸ (toRing X).injective.eq_iff)
  refine ⟨Φ, Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap ((toRing Y).surjective.forall₂.2 (by simp [h, m.ring.eq_iff])),
    fun z a => by rw [mul, ← h]; rfl, fun n p K d => ?_⟩
  have key (v : α → _) (s : ∀ a, v a ∈ (T.sections d).baseChange R) : Φ ∘ v ∘ m.θ ∈ (m.up K).sol (S.units n) (d ∘ m.π) ↔ v ∈ (m.down K).sol (T.units n) d := by
    rw [Problem.mem_sol, Problem.mem_sol, up, down, Set.forall_mem_image, Set.forall_mem_image]
    refine and_congr (iff_of_true (fun _ => (sec d).ge ⟨_, s _, rfl⟩) s) (forall₂_congr fun c _ => ?_)
    have o := Marked.mem_baseChange.1 (sum_mem fun a (_ : a ∈ Finset.univ) => Blocks.mul_mem_baseChange (c.2 a) (s a))
    rw [show ∑ a, _ = Φ (∑ a, v a * c.2 a ⊗ₜ 1) by simp [← m.θ.sum_comp, mul]; simp [Φ], Marked.mem_baseChange, Marked.mem_baseChange]
    refine forall_congr' fun l => ?_
    obtain ⟨a, g, k : toRing Y a = _⟩ := (map_toRing (X := Y) d).ge (o l)
    rw [slice, Prod.map_snd, id, ← k, h]
    exact (mark ..).trans ((m.marks _ p g).trans (mark ..).symm)
  refine subset_antisymm (fun v o => ?_) (Set.image_subset_iff.2 fun v o => (key v (Problem.mem_sol.1 o).1).2 o)
  choose w s k using fun a => (sec d).le ((Problem.mem_sol.1 o).1 (m.θ.symm a))
  obtain rfl : Φ ∘ w ∘ m.θ = v := funext (by simp [k])
  exact ⟨w, (key w s).1 o, rfl⟩

theorem realises {N : X.Rep R} {n K ι} (p : 0 < n) (r : Realises N (sols (S.units n) (m.up K)) ι) : ∃ ι, Realises (N.push f) (sols (T.units n) (m.down K)) ι := by
  obtain ⟨Φ, inj, mul, sol⟩ := m.exists_ring (R := R)
  have i : Injective fun v : α → _ => Φ ∘ v ∘ m.θ := inj.comp_left.comp m.θ.surjective.injective_comp_right
  have low {d} {z : N.push f} (h : z ∈ (N.push f).deg (e'.degree d)) := (sol n p K d).le ((r.level _).le ⟨_, m.deg d ▸ f.fromPush_mem h, rfl⟩)
  choose j k using fun z : N.push f => (N.push f).toMod.induction (P := fun z => ∃ v : α → _, Φ ∘ v ∘ m.θ = ι (f.fromPush _ z))
    (e'.degree.surjective.forall.2 fun _ _ h => (low h).imp fun _ => And.right) (fun _ _ ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, by ext; simp [← a, ← b]⟩) z
  let _ := Variety.Rep.instModuleCarrier (N.push f)
  refine ⟨⟨⟨j, fun _ _ => i ((k _).trans (by ext; simp [← k]))⟩, fun c z => i ((k _).trans ?_)⟩,
    fun y z h => f.fromPush_injective _ m.injective_deg (r.inj ((k y).symm.trans ((congrArg (Φ ∘ · ∘ m.θ) h).trans (k z)))),
    fun q z => m.θ.surjective.forall.2 fun b => inj ((congrFun (k _) b).trans ?_), fun d => le_antisymm ?_ fun v h => ?_⟩
  · exact ((congrArg ι (f.fromPush_pushMap (N.op c) z)).trans (ι.map_smul c _)).trans (by ext; simp [← k])
  · obtain ⟨p, h⟩ := e.surjective (f.ring (e'.reduce q))
    rw [LinearMap.map_smulₛₗ, ← toRing_reduce (X := Y), mul, ← h, r.smul, toRing_reduce, ← k]; rfl
  · rintro _ ⟨z, h, rfl⟩
    obtain ⟨v, a, b⟩ := low h
    exact Set.mem_of_eq_of_mem (i ((k z).trans b.symm)) a
  · obtain ⟨z, h, a⟩ := (r.level _).ge ((sol n p K d).ge ⟨v, h, rfl⟩)
    obtain ⟨z, o, rfl⟩ := (f.bijOn_fromPush N.toMod (e'.degree d)).surjOn (a := z) (by rwa [m.deg])
    exact ⟨z, o, i ((k z).trans a)⟩

section
variable {K : Set (M × (α → R))} (h : K.Finite) {n : ℕ} (p : 0 < n)
include h p

theorem exists_iso : ∃ u : rep Y (T.units n) (m.down K) ⟶ (rep X (S.units n) (m.up K)).push f, Bijective u.hom :=
  (realises_rep Y _ (h.image _)).choose_spec.exists_bijective (m.realises p (realises_rep X _ (h.image _)).choose_spec).choose_spec fun _ => rfl

theorem size_eq (a) : (m.down K).size a (T.units n) = (m.up K).size (a ∘ m.π) (S.units n) := by
  obtain ⟨_, r⟩ := realises_rep X (S.units n) (W := m.up K) (h.image _)
  refine ((m.realises p r).choose_spec.dim _).symm.trans ?_
  rw [dim_push, m.deg, r.dim, m.units]; rfl

theorem homology_le (a : T.ι → ℝ) : (m.down K).homology (T.units n) (fun k => ⌈a k * (T.units n k : ℕ)⌉) ≤ Jets.loss (Fin (S.width + 1)) 1 * (2 * (2 ^ Fintype.card (Fin (T.width + 1)) *
    ∑ j ∈ Finset.Icc (-(S.width + 1) : ℤ) (S.width + 1 + (T.width + 1)), (m.up K).homology (S.units n) fun k => ⌈(a (m.π k) + j) * (S.units n k : ℕ)⌉)) := by
  obtain ⟨u, b⟩ := m.exists_iso h p
  rw [← defect_rep (X := Y) (W := m.down K) _ (h.image _), defect_congr _ u b, defect_push]
  refine defect_le_of_subset _ _ (e.axes (S.units n)) (m.axes n) fun q c U => le_of_eq_of_le ?_
    (Finset.single_le_sum (a := q + U.card) (fun _ _ => Problem.homology_nonneg) (by have := U.card_le_univ; simp at c this ⊢; grind))
  refine .trans (congrArg _ ?_) (defect_rep (X := X) _ (h.image _) _)
  erw [Finset.sum_const (b := f.deg _), m.deg_unit, m.deg]
  refine e.degree.symm.injective (funext fun k => ?_)
  have (x : ℝ) (j : ℤ) (u : ℕ) : ⌈(x + j) * u⌉ = ⌈x * u⌉ + j * u := by rw [← Int.ceil_add_intCast]; simp [add_mul]
  rw [e.degree.symm_apply_apply, this]
  simp [Embedded.axes, Embedded.unit, m.units]; ring

end

variable {K : Set (M × (α → F))}

theorem tendsto_parts {J : Type} [Fintype J] {μ} {b : J → S.ι → ℝ} (t : Problem.Tame μ b) (φ : _ → S.Mark × (β → F)) :
    Tendsto (fun s : Finset K => γ.limit μ (φ '' (Subtype.val '' (s : Set K)))) atTop (𝓝 (γ.limit μ (φ '' K))) :=
  γ.tendsto_limit_of_subset t (fun _ => Set.image_mono (Subtype.coe_image_subset ..)) <| Set.forall_mem_image.2 fun c m =>
    (eventually_finset_mem_atTop (⟨c, m⟩ : K)).mono fun _ h => ⟨c, ⟨_, h, rfl⟩, rfl⟩

omit [Fintype α] [Fintype β] in
theorem map_up {F F' : Type} (φ : F → F') (K) : (m.up K).map φ = m.up (Prod.map id (φ ∘ ·) '' K) ∧ (m.down K).map φ = m.down (Prod.map id (φ ∘ ·) '' K) :=
  ⟨Set.image_comm fun _ => rfl, Set.image_comm fun _ => rfl⟩

theorem dim_eq (a) : γ.dim (m.down K) a = γ.dim (m.up K) (a ∘ m.π) := by
  have {K : Set (M × (α → F))} (h : K.Finite) : γ.dim (m.up K) (a ∘ m.π) = γ.dim (m.down K) a :=
    tendsto_nhds_unique (γ.tendsto_dim_lift (W := m.up K) (h.image _) _) ((γ.tendsto_dim_lift (W := m.down K) (h.image _) a).congr fun i => by
      rw [(m.map_up ..).1, (m.map_up ..).2]; exact congrArg₂ (· / ·) (m.size_eq (h.image _) (γ.pos i) a) (m.vol _))
  exact tendsto_nhds_unique (tendsto_parts (Problem.tame_size a) _) ((tendsto_parts (Problem.tame_size _) _).congr fun s => this (s.finite_toSet.image _))

theorem isCycle (h : γ.IsCycle (m.up K)) : γ.IsCycle (m.down K) := by
  obtain ⟨a₀, h⟩ := h.exists_nat
  refine eventually_atTop.2 ⟨fun _ => a₀ + (S.width + 1), fun a l => γ.defect_nonneg.antisymm' ?_⟩
  let J := Finset.Icc (-(S.width + 1) : ℤ) (S.width + 1 + (T.width + 1))
  let C := Jets.loss (Fin (S.width + 1)) 1 * (2 * 2 ^ Fintype.card (Fin (T.width + 1)))
  have {K : Set (M × (α → F))} (h : K.Finite) : γ.defect (m.down K) a ≤ C * ∑ j ∈ J, γ.defect (m.up K) fun k => a (m.π k) + j :=
    le_of_tendsto_of_tendsto' (γ.tendsto_lift (W := m.down K) (Problem.tame_homology _) (h.image _))
      ((tendsto_finsetSum J fun j _ => γ.tendsto_lift (W := m.up K) (Problem.tame_homology _) (h.image _)).const_mul C) fun i => by
      rw [← Finset.sum_div, ← mul_div_assoc, ← show _ = S.vol _ from m.vol _, mul_assoc, mul_assoc, (m.map_up ..).1, (m.map_up ..).2]
      exact div_le_div_of_nonneg_right (m.homology_le (h.image _) (γ.pos i) a) (γ.vol_pos T i).le
  exact (le_of_tendsto_of_tendsto' (tendsto_parts (Problem.tame_homology a) _) ((tendsto_finsetSum J fun j _ => tendsto_parts (Problem.tame_homology _) _).const_mul C)
    fun s => this (s.finite_toSet.image _)).trans_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j k => h _ fun i => by
      linarith [show (a₀ + (S.width + 1) : ℝ) ≤ a (m.π i) from l _, show (-(S.width + 1) : ℝ) ≤ j from mod_cast (Finset.mem_Icc.1 k).1]))

variable [IsHard (lin R)] [AlgClosed R] [f.Moderate]

omit [Fintype α] [Fintype β] in
include m in
theorem has_push {N : Family X R ℕ} {w g x} (h : Has (N.twist (axesAt X γ id) g) w (ray X γ g * x)) :
    Has (Family.twist (axesAt Y γ id) ⟨fun i => (N i).push f⟩ (S.width + 1 + g)) w (ray Y γ (S.width + 1 + g) * Λ.push f x) := by
  have deg (j : ℤ) (i) : f.deg (j • (axesAt Y γ id i).deg) = j • (axesAt X γ id i).deg := (map_zsmul ..).trans (congrArg _ (m.deg_unit _))
  have t : Mild γ (fun i => Cut.twistF R ((S.width + 1 : ℤ) • (axesAt X γ id i).deg) ⋙ Cut.repPushforwardFunctor R f) 1 := by
    refine ⟨fun _ => one_pos, fun _ => inferInstance, fun _ M _ => inferInstanceAs (Spaced ((M.twist _).push f)), fun _ _ _ _ ⟨u, v, a, b, c⟩ =>
      ⟨Rep.pushMap (Rep.twistMap u _) f, Rep.pushMap (Rep.twistMap v _) f, f.pushMap_injective a, f.pushMap_exact b, f.pushMap_surjective c⟩,
      fun o s j l => o.le (s (j + (S.width + 1)) (by omega)) fun c => (div_one _).trans_le ((dim_push ..).trans_le ((dim_twist ..).trans_le (by erw [deg, ← add_smul]; rfl))),
      fun o _ _ r _ j l => ?_⟩
    obtain ⟨ε, small, le⟩ := o.window (.Icc 0 (j + 2 * (S.width + 1) + (T.width + 1))) (fun _ _ => defect_nonneg ..) fun j l => r j (Finset.mem_Icc.1 l).1
    refine o.le (o.mul (Jets.loss_pos 1).le (o.mul zero_le_two (o.mul (by positivity) small))) fun c => (div_one _).trans_le <|
      (defect_push (c.B.twist _) ..).trans_le (defect_le_of_subset _ _ (axesAt X γ id c.stage) (m.axes _) fun q b U => ?_)
    have := U.card_le_univ
    refine le_of_eq_of_le ((defect_twist ..).trans (congrArg _ ?_)) (le c (j + q + U.card + (S.width + 1)) (by simp at b this ⊢; grind))
    erw [deg, Finset.sum_const (b := f.deg _), m.deg_unit]
    exact show _ + U.card • (axesAt X γ id c.stage).deg + _ = _ • (axesAt X γ id c.stage).deg by module
  have push {c : ℕ → ClassSpace X R} {x} (l : γ.LimCl c x) : γ.LimCl (fun i => ClassSpace.push f (c i)) (Λ.push f x) := (l.push f).congr (by simp [m.vol])
  have := h.map t (c := 1) (by simp [m.vol]) ((Λ.push f).1 ∘ₗ .mulLeft ℝ (ray X γ (S.width + 1))) fun E w x good h l s => by
    have key (i) (j : ℤ) (l : 0 ≤ j) : (t.obj id E i).Good (j • (axesAt Y γ id i).deg) ∧ (t.obj id E i).cl = ClassSpace.push f (E.twist (axesAt X γ id) (S.width + 1) i).cl := by
      have G (n : ℕ) : (E.twist (axesAt X γ id) (S.width + 1) i).Good (f.deg (j • (axesAt Y γ id i).deg + n • (axesAt Y γ id i).deg)) := by
        rw [← natCast_zsmul, ← add_smul, deg]; exact Mod.good_twist.2 (by rw [← add_smul]; exact good i _ (by omega))
      have r : (E.twist (axesAt X γ id) (S.width + 1) i).RegularFrom (f.deg (axesAt Y γ id i).deg) (f.deg (j • (axesAt Y γ id i).deg)) := fun n =>
        (Rep.Fine.of_good (G n) inferInstance inferInstance).cast (by rw [map_add, map_nsmul])
      have pol := e'.polarises (T.units_pos (γ.pos i))
      have b (n) := bijective_pushMap _ f (Rep.bijective_toCohomology_part (G n))
      exact ⟨(good_of_ray _ pol.ample b).2 (r.push _ pol (generated_unit Y _)).1.good, (Rep.like_of_ray _ pol.ample b).cl.trans
        (ClassSpace.push_cl _ ((EventuallyRegularSections.isSheaf (γ.stages S).ample (M := E) (eventually_atTop.2 ⟨0, fun j l i => good i j l⟩) i).twist _) pol r).symm⟩
    exact has_of_good (by simpa using h.pos) (fun i j l => (key i j l).1) s ((push (limCl_ray l _)).congr fun i => by rw [(key i 0 le_rfl).2]; simp)
  rw [one_mul, LinearMap.comp_apply, LinearMap.mulLeft_apply, ray_ray] at this
  rw [(limCl_ray (push x.lim) _).unique (push (limCl_ray x.lim (S.width + 1 + g))) fun i => by rw [← deg, ClassSpace.push_twist]]
  refine this.congr fun i => ?_
  rw [show t.obj id (N.twist (axesAt X γ id) g) i = ((N i).twist (f.deg ((S.width + 1 + g) • (axesAt Y γ id i).deg))).push f by rw [deg, add_smul _ g, ← twist_eq]; rfl]
  exact exists_pushTwist _ _ m.injective_deg

theorem cl_eq (h : γ.IsCycle (m.up K)) : γ.cl Y (m.down K) = Λ.push f (γ.cl X (m.up K)) := by
  obtain ⟨V, s, c, d⟩ := γ.exists_countable (m.up K)
  obtain ⟨L, l, rfl : m.up L = V⟩ := Set.subset_image_iff.1 s
  obtain ⟨k, eq⟩ := h.subset (X := X) s d
  rw [eq, ((m.isCycle h).subset (V := m.down L) (Set.image_mono l) fun a p => by rw [dim_eq, dim_eq, d (a ∘ _) fun _ => p _]).2]
  obtain ⟨a, P, p⟩ := k.exists_follows X c
  let Q (i) : Set (M × (α → R)) := Prod.map m.upper (· ∘ m.θ) ⁻¹' P i
  have fin (i) : (Q i).Finite := (p.finite i).preimage (m.inj.prodMap m.θ.surjective.injective_comp_right).injOn
  replace p : Follows (X := X) γ a (m.up L) (m.up <| Q ·) := by
    convert follows_sep p (s := .range m.upper) (Set.forall_mem_image.2 fun _ _ => ⟨_, rfl⟩) using 2
    rw [up, Set.image_preimage_eq_inter_range, Set.range_prodMap, m.θ.injective.surjective_comp_right.range_eq, Set.prod_univ]; rfl
  obtain ⟨a₀, z⟩ := (m.isCycle k).exists_nat
  have q : Follows (X := Y) γ (a ⊔ a₀) (m.down L) (m.down <| Q ·) := by
    refine ⟨fun i => (fin i).image _, Set.forall_mem_image.2 fun c o => ?_, fun j l => ?_, fun j l => z _ fun _ => mod_cast by omega⟩
    · obtain ⟨x, a, b⟩ := p.mem _ ⟨c, o, rfl⟩
      exact ⟨x ∘ m.θ.symm, by simp [a], b.mono fun i o => ⟨(c.1, _), by simpa [Q, comp_def] using Set.image_preimage_subset _ (P i) o, rfl⟩⟩
    rw [dim_eq]
    exact (p.tendsto j (by omega)).congr fun i => congrArg₂ _
      ((dim_rep _ ((fin i).image _) j).trans ((m.size_eq (fin i) (γ.pos i) fun _ => j).symm.trans (dim_rep _ ((fin i).image _) j).symm)) (m.vol _).symm
  exact (q.hasClass (m.isCycle k)).unique (eventually_atTop.2 ⟨_, fun _ => Has.mono <| (m.has_push (p.hasClass k).exists.choose_spec).congr fun i =>
    have ⟨u, b⟩ := m.exists_iso (fin i) (γ.pos i); ⟨Rep.twistMap u _, b⟩⟩)

end Fold
end GaussianVarieties.Weil
