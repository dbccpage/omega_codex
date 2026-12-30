import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {P α β ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} (L : Flat fun _ => M) {a b : Deg H} [Fintype α] [Fintype β] [Fintype ι]

theorem Rk_span_eq {K N : Type} [OpField K] [AddCommGroup N] [Module Kᵐᵒᵖ N] (f : N →ₗ[Kᵐᵒᵖ] β → K) (z : Rk f.ker ⊥ = 0) (x : ι → α → N) :
    Rk (Submodule.span Kᵐᵒᵖ (.range x)) ⊥ = .ofReal (Mx.rk (.of fun (p : α × β) j => f (x j p.1) p.2)) := by
  let g : (α → N) →ₗ[Kᵐᵒᵖ] α × β → K := .pi fun p => .proj p.2 ∘ₗ f ∘ₗ .proj p.1
  rw [← Rk.map_add_ker g, ← Mx.Rk_img, Mx.img_eq_span, Submodule.map_span, ← Set.range_comp]
  refine (congrArg _ (nonpos_iff_eq_zero.1 ?_)).trans (add_zero _)
  exact le_trans (Rk.mono (X' := .pi .univ fun _ => f.ker) (Y' := .pi .univ fun _ => ⊥) (fun v m i _ => funext fun k => congrFun m.2 (i, k)) (by simp)) (by simp only [Rk.pi, z]; simp)

variable (α) in
def onEach (a b : Deg H) (y : Y.flat.Fn) := (Free.act L a b y).compLeft α

def lims (x : I → α → M.obj a) (i : α) := L.lim a (x · i)

omit [Fintype α] in
theorem lims_smul (c : I → Y.C) (x : I → α → M.obj a) : lims L (fun q => op (c q) • x q) = op (mk₃ c) • lims L x := funext fun _ => L.lim_smul ..

def limits (N : I → Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a)) : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a) where
  carrier := {ξ | ∃ x, lims L x = ξ ∧ ∀ q, lims L (fun _ => x q) ∈ N q}
  zero_mem' := have e : lims L (fun _ => 0 : I → α → M.obj a) = 0 := funext fun _ => map_zero _; ⟨_, e, fun _ => e ▸ zero_mem _⟩
  add_mem' := by
    have e (x y : I → α → M.obj a) : lims L (fun q => x q + y q) = lims L x + lims L y := funext fun _ => map_add ..
    rintro _ _ ⟨x, rfl, h⟩ ⟨y, rfl, k⟩; exact ⟨_, e x y, fun q => e .. ▸ add_mem (h q) (k q)⟩
  smul_mem' := MulOpposite.forall.2 <| mk₃_surjective.forall.2 <| by
    rintro c _ ⟨x, rfl, h⟩; exact ⟨_, lims_smul .., fun q => lims_smul L (fun _ => c q) (fun _ => x q) ▸ Submodule.smul_mem _ _ (h q)⟩

variable {L} {N N' : I → Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a)}

omit [Fintype α] in
theorem limits_mono (l : N ≤ N') : limits L N ≤ limits L N' := fun _ => .imp fun _ => .imp_right fun h q => l q (h q)

theorem exists_same {x y : I → α → M.obj a} (e : lims L x = lims L y) : ∃ t : I → Y.C, mk₃ t = 1 ∧ ∀ q, op (t q) • x q = op (t q) • y q := by
  have null (i) := L.lim_eq_zero.1 ((map_sub (L.lim a) ..).trans (sub_eq_zero.2 (congrFun e i)))
  refine (exists_kill (K := Y.C) (x - y) fun ε p => ((tendsto_finsetSum .univ fun i _ => null i).eventually_le_const (by simpa)).mono fun q => le_trans ?_).imp
    fun _ => .imp_right fun h q => sub_eq_zero.1 ((smul_sub ..).symm.trans (h q))
  rw [← Rk.pi (M := fun _ : α => M.obj a)]
  exact Rk.mono (Submodule.span_le.2 (Set.singleton_subset_iff.2 fun i _ => Submodule.mem_span_singleton_self _)) (by simp)

omit [Fintype α] in
theorem smul_mem_of {W : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a)} {x} (c : Y.C) (m : lims L (fun _ => x) ∈ W) : lims L (fun _ => op c • x) ∈ W :=
  lims_smul L (fun _ => c) (fun _ => x) ▸ W.smul_mem _ m

theorem limits_iInf (N : ι → I → Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a)) : ⨅ g, limits L (N g) ≤ limits L fun q => ⨅ g, N g q := fun ξ m => by
  suffices ∀ s : Finset ι, ∃ x, lims L x = ξ ∧ ∀ q, ∀ g ∈ s, lims L (fun _ => x q) ∈ N g q from (this .univ).imp fun _ => .imp_right (by simp)
  refine Finset.cons_induction ?_ fun g s _ ⟨x, e, h⟩ => ?_
  · choose x e using fun i => L.lim_surjective (ξ i); exact ⟨fun q i => x i q, funext e, by simp⟩
  obtain ⟨y, rfl, k⟩ := (Submodule.mem_iInf _).1 m g
  obtain ⟨t, one, same⟩ := exists_same e
  exact ⟨fun q => op (t q) • x q, by rw [lims_smul, one, op_one, one_smul, e],
    fun q => (Finset.forall_mem_cons ..).2 ⟨by simp only [same]; exact smul_mem_of _ (k q), fun g m => smul_mem_of _ (h q g m)⟩⟩

theorem Rk_limits_le {r : I → ℝ} {s} (h : ∀ q, Rk (N q) ⊥ ≤ .ofReal (r q)) (t : Tendsto r tripleUltrafilter (𝓝 s)) : Rk (limits L N) ⊥ ≤ .ofReal s := Rk_le_of_finite fun n ξ m => by
  have key (x : Fin n → I → α → M.obj a) : Tendsto (fun q => Rk (Submodule.span Y.Cᵐᵒᵖ (.range (x · q))) ⊥) tripleUltrafilter (𝓝 (Rk (Submodule.span Y.flat.Cᵐᵒᵖ (.range (lims L <| x ·))) ⊥)) := by
    rw [Rk_span_eq (N := L.mod.obj a) _ (L.limit.of_module.shows a).ker]
    exact (ENNReal.tendsto_ofReal (tendsto_limitMatrix _)).congr fun q => (Rk_span_eq _ ((L.of q).shows a).ker (x · q)).symm
  choose x e mem using m
  obtain rfl := funext e
  exact le_of_tendsto_of_tendsto' (key x) (ENNReal.tendsto_ofReal t) fun q => (tendsto_nhds_unique tendsto_const_nhds (key fun j _ => x j q)).trans_le
    ((Rk.mono_left (Submodule.span_le.2 (Set.range_subset_iff.2 (mem · q)))).trans (h q))

variable (L) in
def IsLimitOf (f : (β → L.mod.obj b) →ₗ[Y.flat.Cᵐᵒᵖ] α → L.mod.obj a) (g : I → (β → L.mod.obj b) →ₗ[Y.flat.Cᵐᵒᵖ] α → L.mod.obj a) : Prop :=
  ∃ φ : I → (β → M.obj b) →ₗ[Y.Cᵐᵒᵖ] α → M.obj a, (∀ x, f (lims L x) = lims L fun q => φ q (x q)) ∧ ∀ q x, g q (lims L fun _ => x) = lims L fun _ => φ q x

omit [Fintype α] [Fintype β] in
theorem IsLimitOf.range_le {f g} (h : IsLimitOf (α := α) (β := β) (a := a) (b := b) L f g) : f.range ≤ limits L (g · |>.range) := by
  obtain ⟨φ, e, k⟩ := h
  rintro _ ⟨ξ, rfl⟩
  choose x eq using fun i => L.lim_surjective (ξ i)
  exact ⟨_, (e fun q i => x i q).symm.trans (congrArg f (funext eq)), fun q => ⟨_, k q _⟩⟩

omit [Fintype β] in
theorem IsLimitOf.comap_le {f g} (h : IsLimitOf (β := β) (b := b) L f g) : (limits L N).comap f ≤ limits L fun q => (N q).comap (g q) := fun ξ ⟨y, same, m⟩ => by
  obtain ⟨φ, e, k⟩ := h
  choose x eq using fun i => L.lim_surjective (ξ i)
  obtain rfl : lims L (fun q i => x i q) = ξ := funext eq
  obtain ⟨t, one, same⟩ := exists_same (same.trans (e _))
  exact ⟨fun q => op (t q) • (x · q), by rw [lims_smul, one, op_one, one_smul], fun q => by rw [Submodule.mem_comap, k, map_smul, ← same]; exact smul_mem_of _ (m q)⟩

omit [Fintype α] in
theorem isLimitOf_each {y} (m : y ∈ Y.all.sec ↑(a - b)) : IsLimitOf L (onEach α L b a (Y.steady y)) fun _ => onEach α L b a (Y.steady y) :=
  have e (x : I → α → M.obj b) := funext fun i => Free.act_lim L (fun _ => m) (steady_mem m) (x · i)
  ⟨fun _ => (mul M b a y).hom.compLeft α, e, fun _ x => e fun _ => x⟩

theorem isLimitOf_blocks {s : α → β → I → Y.Ring} (m : ∀ i j q, s i j q ∈ Y.all.sec ↑(a - b)) (k : ∀ i j, Y.seq (s i j) ∈ Y.wideSec ↑(a - b)) :
    IsLimitOf L (blocks (Free.act L b a <| Y.seq <| s · ·)) fun q => blocks (Free.act L b a <| Y.steady <| s · · q) := by
  refine ⟨fun q => blocks fun i j => (mul M b a (s i j q)).hom, fun x => funext fun i => ?_, fun q x => funext fun i => ?_⟩ <;> simp only [lims, blocks_apply, ← Finset.sum_fn, map_sum]
  exacts [Finset.sum_congr rfl fun j _ => Free.act_lim L (m i j) (k i j) _, Finset.sum_congr rfl fun j _ => Free.act_lim L (fun _ => m i j q) (steady_mem (m i j q)) _]

end FormsAsCovers.Summit.Prime.Yoneda
