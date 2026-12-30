import Gln.GaussianModel.Varieties.MarkedSpace.HallMarriage
import Gln.GaussianModel.Cohomology.Formula.Minimax

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology Submodule Filter Topology GaussianFoundations.Laurent MulOpposite
open GaussianFoundations (Site)
open RamanujanBound (copyAlong IsHard)
variable {Λ C C' F J V V' α I κ : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [Ring C] [Ring C'] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype α]
  [OpField F] {s : Finset J} {ε : ℝ}

section
variable {x : Marked Λ C J V} {y : Marked Λ C J V'} {P : Conds J C α}

theorem gain_along (ρ : C' →+* C) (w) (P : Conds J C' α) (o) : gain (x.along ρ) (y.along ρ) s w P o = gain x y s (ρ <| w ·) (P.map ρ) (ρ <| o ·) := by
  rw [gain, sol_along, sol_along]; rfl

variable [FinDim Λ x.top] [FinDim Λ y.top]

theorem gain_eq (w o) : gain x y s w P o = letI Q := P ∪ .ofTuple s w o; x.dim Q - x.dim (insert (none, o) Q) - (y.dim Q - y.dim (insert (none, o) Q)) := by
  rw [gain, ← map_sol_tuple, ← map_sol_tuple, rdim_map_form_eq_dim_sub, rdim_map_form_eq_dim_sub]

theorem Linear.gain_le {g} (h : x.Linear y g) (u : P.Uses s) (w o) :
    gain x y s w P o ≤ rdim Λ ↥(x.solve s w ⊓ g.ker) + (Fintype.card α + (P ∪ Conds.ofTuple s w o).ncard) * x.loss y s g := by
  grw [← h.excess_map_form_le (u.union (Conds.uses_ofTuple w o)) o, map_sol_tuple, map_sol_tuple]; exact le_kernel inf_le_right

end

theorem linear_evens (f g : Option J → F) (ψ : F) : (ofTuple f).Linear (ofTuple g) (.mulRight F (evens ψ)) := fun _ _ => (commute_halves ..).right_comm _

theorem exists_spectators {τ : Type} [MulAction GaussianFoundations.Laurent.Sym τ] [Nominal τ] (a : τ) : ∃ ρ : F →+* F, ∀ e, a ⫫ ρ e :=
  let ⟨_, c, l⟩ := exists_lies a; let ⟨e, h⟩ := Angles.Exact.exists_onto_compl c; ⟨copyAlong e, fun x => ⟨_, l, h ▸ RamanujanBound.lies_copyAlong e x⟩⟩

def mix (e a b : F) : F := e * a + (1 - e) * b

@[simp] theorem mix_self (e a : F) : mix e a a = a := by simp [mix, sub_mul]

theorem realDim_mix₂ (x : Marked Λ F J V) [FinDim Λ x.top] (m : κ → Option J) {ρ : F →+* F} {a b : κ → F} (h : ∀ e, (a, b) ⫫ ρ e) {e} (i : e * e = e) :
    letI K (a : κ → F) := x.top ⊓ ⨅ k, (x.cond (m k)).comap (x.act (op (a k)))
    rdim Λ (K fun k => mix (ρ e) (a k) (b k)) = ‖e‖ * rdim Λ (K a) + (1 - ‖e‖) * rdim Λ (K b) := by
  let K (a : κ → F) := x.top ⊓ ⨅ k, (x.cond (m k)).comap (x.act (op (a k)))
  have step {a b : κ → F} {c v} (e : ∀ k, c * b k = a k * c) (m : v ∈ K a) : x.act (op c) v ∈ K b := ⟨x.act_top _ m.1, (mem_iInf _).2 fun k => by
    have := x.act_cond (op c) ((mem_iInf _).1 m.2 k)
    rwa [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul, ← op_mul, e, op_mul, map_mul]⟩
  have part {a c : κ → F} {e} (i : e * e = e) (h : ∀ e k, Commute (a k) (ρ e)) (l : ∀ k, ρ e * c k = a k * ρ e) (r : ∀ k, ρ e * a k = c k * ρ e) :
      rdim Λ ((K c).map (x.act (op (ρ e)))) = rdim Λ (K a) * ‖e‖ := by
    have ii (v) : x.act (op (ρ e)) (x.act (op (ρ e)) v) = x.act (op (ρ e)) v := by rw [← Module.End.mul_apply, ← map_mul, ← op_mul, ← map_mul, i]
    rw [show (K c).map _ = (K a).map (x.act (op (ρ e))) from
      le_antisymm (map_le_iff_le_comap.2 fun v m => ⟨_, step r m, ii v⟩) (map_le_iff_le_comap.2 fun v m => ⟨_, step l m, ii v⟩)]
    let y := (x.along ρ).restrict (K a) fun _ _ => step fun k => (h ..).symm
    have : FinDim Λ y.top := finDim_inf
    exact rdim_map_act_eq_mul_norm (x := y) e
  have ha (e k) := ((prod_apart.1 (h e)).1.apply k).commute
  have hb (e k) := ((prod_apart.1 (h e)).2.apply k).commute
  have j : ρ e * ρ e = ρ e := by rw [← map_mul, i]
  have l (k) : ρ e * mix (ρ e) (a k) (b k) = ρ e * a k := by simp [mix, mul_add, ← mul_assoc, mul_sub, j]
  have c (k) : Commute (mix (ρ e) (a k) (b k)) (ρ e) := .add_left (.mul_left rfl (ha ..)) (.mul_left (.sub_left (.one_left _) rfl) (hb ..))
  have l' (k) : ρ (1 - e) * mix (ρ e) (a k) (b k) = ρ (1 - e) * b k := by rw [map_sub, map_one, one_sub_mul, l]; simp [mix]
  have c' (k) : Commute (mix (ρ e) (a k) (b k)) (ρ (1 - e)) := by simpa using (Commute.one_right _).sub_right (c k)
  rw [mul_comm, mul_comm (1 - _), ← rank_one_sub i, ← part i ha (fun k => (l k).trans (ha ..).symm) fun k => ((c k).trans (l k)).symm,
    ← part (IsIdempotentElem.one_sub i) hb (fun k => (l' k).trans (hb ..).symm) fun k => ((c' k).trans (l' k)).symm, ← realModuleDim_inf_ker_add_map (x.act (op (ρ e))), add_comm]
  refine congrArg (fun A : Submodule Λ V => _ + rdim Λ A) (le_antisymm (fun v m => ⟨v, m.1, by simpa using m.2⟩) (map_le_iff_le_comap.2 fun v m => ⟨step (fun k => (c' k).symm) m, ?_⟩))
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, ← op_mul, ← map_mul, one_sub_mul, i]; simp

theorem solve_mix (x : Marked Λ F J V) [FinDim Λ x.top] {ρ : F →+* F} {a b : Option J → F} (h : ∀ e, (a, b) ⫫ ρ e) {e} (i : e * e = e) :
    rdim Λ (x.solve s fun k => mix (ρ e) (a k) (b k)) = ‖e‖ * rdim Λ (x.solve s a) + (1 - ‖e‖) * rdim Λ (x.solve s b) := by
  rw [solve, solve, solve, iInf_subtype', iInf_subtype', iInf_subtype']
  exact realDim_mix₂ x (Subtype.val : s.insertNone → _) (a := (a ·)) (b := (b ·))
    (fun e => (h e).of fun _ k => Prod.ext (funext fun j => congr($(k).1 j)) (funext fun j => congr($(k).2 j))) i

variable {f g w : Option J → F}

theorem pair_kernel_mix {ρ : F →+* F} {a b : F} (h : ∀ e, (f, a, b) ⫫ ρ e) {e} (i : e * e = e) :
    pair s w (kernel f (mix (ρ e) a b)) = ‖e‖ * pair s w (kernel f a) + (1 - ‖e‖) * pair s w (kernel f b) := by
  have key (a) : pair s w (kernel f a) = rdim F ↥((ofTuple w).top ⊓ ⨅ k : Option s.insertNone, ((ofTuple w).cond (k.elim none (·))).comap ((ofTuple w).act (op (k.elim a (f ·))))) := by
    refine pair_comm.trans (congrArg (fun A : Submodule F F => rdim F A) (Submodule.ext fun v => ?_))
    simp [mem_solve, Option.forall, kernel, mul_sub, sub_eq_zero, eq_comm (a := v), mul_proj]; tauto
  rw [key, key, key, ← realDim_mix₂ (ρ := ρ) _ _ (fun e => ?_) i]
  · exact congrArg (fun A : Submodule F F => rdim F ↥(_ ⊓ A)) (iInf_congr fun k => by cases k <;> simp)
  · simp only [prod_apart] at h; simp [pi_apart, Option.forall, h, (h e).1.apply]

def Bounded (s : Finset J) (f g w : Option J → F) (r : ℝ) : Prop := ∀ (α : Type) [Fintype α] (P : Conds J F α) o, P.Uses s → gain (ofTuple f) (ofTuple g) s w P o ≤ r

variable [IsHard (lin F)] [Countable J]

theorem hall_limit [Fintype κ] (U : Ultrafilter I) {w : κ → I → Option J → F} {r : κ → I → ℝ} (h : ∀ k i, Bounded s f g (w k i) (r k i)) (pos : 0 < ε) :
    ∃ ψ, Carries s ε f g ψ ∧ ∀ k, ∀ᶠ i in U, pair s (w k i) (kernel f ψ) ≤ r k i + ε := by
  obtain ⟨S, cS, lf, hall⟩ := hall_wild (_root_.cond · g f) s
  obtain ⟨T, sub, cT, big⟩ := Set.Infinite.exists_subset_countable_infinite (s := Sᶜ) (let ⟨e, h⟩ := Angles.Exact.exists_onto_compl cS; h ▸ Set.infinite_range_of_injective e.2)
  choose σ _ lw using fun k i => Formula.exists_move_into (Nominal.lies (w k i)) Set.countable_empty big (by simp)
  simp only [Set.inter_empty, Set.empty_union] at lw
  let π := Neumann.Ultra.mk U (R := fun _ => F)
  let ρ := π.comp (Pi.constRingHom I F)
  let B (A : Set Site) := FreeRing {a : I → F // Lies A a}
  let val {A} : B A →+* (I → F) := FreeRing.lift (·)
  have vo {A} (a : {a : I → F // Lies A a}) : val (.of a) = a := FreeRing.lift_of ..
  let ev {A} (i) : B A →+* F := (Pi.evalRingHom _ i).comp val
  have lv {A} (i) (a : B A) : Lies A (ev i a) := by
    induction a using FreeRing.induction_on with
    | neg_one => exact .of_fixed (by simp)
    | of a => simpa [ev, vo] using a.2.apply i
    | add _ _ a b => simpa using (lying F A).add_mem a b
    | mul _ _ a b => simpa using (lying F A).mul_mem a b
  have comm {A x} (l : Lies Aᶜ x) (a : B A) : Commute (π.comp val a) (ρ x) := .map (y := fun _ => x) (funext fun i => Apart.commute ⟨_, lv i a, l⟩) π
  let W {A} (l : T ⊆ A) (k j) : B A := .of ⟨fun i => σ k i • w k i j, T, l, cT, fun _ e => funext fun i => ((lw k i).apply j).fixed e⟩
  let back {A} (k i) : B A →+* F := (copyAlong (σ k i)⁻¹.toEmbedding).comp (ev i)
  have eW {A} (l : T ⊆ A) (k i j) : back k i (W l k j) = w k i j := by simp [back, W, ev, val, Angles.Exact.copy_perm, B]
  have lim {A} {f : Option J → F} (l : Lies Aᶜ f) (k) {α} [Fintype α] {P : Conds J (B A) α} (u : P.Uses s) :
      Tendsto (fun i => ((ofTuple f).along (back k i)).dim P) U (𝓝 ((ofKernels _ _ fun a j => comm (l.apply j) a).dim P)) :=
    (tendsto_dim_kernels u.1 π (Neumann.Ultra.tendsto_norm U) ev (fun _ => f) (fun i a j => Apart.commute ⟨_, lv i a, l.apply j⟩) (fun _ => rfl) (fun _ => rfl) _).congr fun i => by
      rw [dim_apart (S := Aᶜ) u.1 (by simpa using lv i) l.apply, ← dim_copy (u.map _).1 (σ k i)⁻¹.toEmbedding (1 : GaussianFoundations.Laurent.Sym).toEmbedding, dim, dim, sol_along]
      rw [show (copyAlong (Equiv.toEmbedding 1) <| f ·) = f by simp only [Angles.Exact.copy_perm 1, one_smul], Conds.map, Conds.map, Set.image_image]; rfl
  have lf' : Lies Sᶜᶜ (_root_.cond · g f) := by rwa [compl_compl]
  obtain ⟨ψ, lψ, car, hall⟩ := hall (ρ := ρ) (c := π.comp (val (A := Sᶜ))) ⟨Set.range_subset_iff.2 fun a => by
    induction a using FreeRing.induction_on with
    | neg_one => simp
    | of a =>
      obtain ⟨T, s, c, l⟩ := a.2.exists_countable
      refine Formula.mem_off.2 ⟨T, c, Set.subset_compl_iff_disjoint_left.1 s, FormsAsCovers.Hall.mem_wild.2 fun x o => .map (x := fun _ => x) (funext fun i => ?_) π⟩
      simpa [vo] using (o.apart (l.apply i) disjoint_compl_left).commute.eq
    | add _ _ a b => simpa using add_mem a b
    | mul _ _ a b => simpa using mul_mem a b, S, cS, fun x l => ⟨.of ⟨fun _ => x, l.of fun _ e => funext fun _ => e⟩, congrArg π (FreeRing.lift_of ..)⟩⟩
    (fun b a j => comm ((lf'.apply b).apply j) a) (W sub) cT (Set.subset_compl_iff_disjoint_left.1 sub) _ (half_pos pos)
  refine ⟨ψ, car.mono le_rfl (half_le_self pos.le), fun k => ?_⟩
  obtain ⟨α, _, P, o, u, le⟩ := hall k
  obtain ⟨τ, fix, lk⟩ := (lies_prod.2 ⟨(lf.apply false).mono (Set.subset_compl_comm.1 sub), lψ⟩).exists_copy cT (Nominal.lies (kernel f ψ))
  have a := lim lk k (Conds.uses_ofTuple (W le_rfl k) fun _ : Unit => 1)
  have u' := u.union (Conds.uses_ofTuple (W sub k) o)
  have b (b) := (lim (lf'.apply b) k u').sub (lim (lf'.apply b) k (u'.insert o))
  replace b := (b false).sub (b true)
  simp only [← gain_eq, gain_along, eW, ← rdim_solve_eq_dim] at a b
  filter_upwards [a.eventually_lt (b.add_const ε) (lt_of_eq_of_lt (congrArg (fun A : Submodule _ _ => rdim _ A) (Submodule.ext fun v => by
    have := mul_proj (a := f none) (b := ψ) (ρ.comp (MulSemiringAction.toRingHom _ F τ)) (v := v)
    simp only [Prod.ext_iff, funext_iff, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, _root_.cond] at fix
    simp only [mem_inf, mem_solve_kernels]
    simp [fix] at this
    simp [kernel, smul_sub, mul_sub, sub_eq_zero, eq_comm (a := v), this, fix, W, val, B]; tauto)) (le.trans_lt (by linarith)))] with i lt
  refine le_trans (.trans (le_of_eq ?_) lt.le) (add_le_add_left (h k i _ _ _ (u.map _)) _)
  rw [← pair_copy (1 : GaussianFoundations.Laurent.Sym).toEmbedding τ.toEmbedding]
  simp only [Angles.Exact.copy_perm, one_smul, ← eW le_rfl k i]; rfl

theorem hall (s : Finset J) (f g : Option J → F) (pos : 0 < ε) : ∃ ψ, Carries s ε f g ψ ∧ ∀ w r, Bounded s f g w r → pair s w (kernel f ψ) ≤ r + ε := by
  have : Nonempty {p : _ × ℝ // Bounded s f g p.1 p.2} := ⟨(0, 1), fun _ _ _ _ _ => (sub_le_self _ realModuleDim_nonneg).trans (rdim_leftIdeal_le_one _)⟩
  refine (Formula.minimax (fun (_ : Unit) (ψ : {ψ // Carries s ε f g ψ}) (p : {p : _ × ℝ // Bounded s f g p.1 p.2}) => pair s p.1.1 (kernel f ψ) - p.1.2) pos.le
    (fun ψ ψ' t a b => ?_) (fun _ _ p p' t a b => ?_) fun I U l => ?_).elim fun ψ h => ⟨ψ, ψ.2, fun w r b => by simpa [add_comm] using h () ⟨(w, r), b⟩⟩
  · obtain ⟨e, i, rfl⟩ := exists_idempotent F a b
    obtain ⟨ρ, h⟩ := exists_spectators (F := F) ((f, ψ.1, ψ'.1), g, fun j => proj (f none) (f j))
    refine ⟨⟨mix (ρ e) ψ ψ', fun j m => norm_proj_le.1 ?_⟩, fun _ p => by rw [pair_kernel_mix (fun e => (prod_apart.1 (h e)).1) i]; linarith⟩
    simp only [prod_apart] at h
    have key (e) {ψ} (a : ψ ⫫ ρ e) (c : Carries s ε f g ψ) : ‖proj (f none) (f j) * (ρ e * ψ * g j)‖ ≤ ε * ‖e‖ := by
      have b := a.mul ((h e).2.1.apply j)
      grw [mul_assoc, ← b.commute.eq, ← mul_assoc, (((h e).2.2.apply j).mul b).rank_mul, norm_proj_le.2 (c j m), Neumann.norm_map]
    grw [mix, add_mul, mul_add, norm_add_le, ← map_one ρ, ← map_sub, key _ (h _).1.2.1 ψ.2, key _ (h _).1.2.2 ψ'.2, rank_one_sub i]; linarith
  · obtain ⟨e, i, rfl⟩ := exists_idempotent F a b
    obtain ⟨ρ, h⟩ := exists_spectators (F := F) (p.1.1, p'.1.1)
    have key (f) : pair s (fun k => mix (ρ e) (p.1.1 k) (p'.1.1 k)) f = ‖e‖ * pair s p.1.1 f + (1 - ‖e‖) * pair s p'.1.1 f := solve_mix (ofTuple f) h i
    refine ⟨⟨(fun k => mix (ρ e) (p.1.1 k) (p'.1.1 k), ‖e‖ * p.1.2 + (1 - ‖e‖) * p'.1.2), fun α _ P o u => ?_⟩, fun ψ _ => by dsimp only; rw [key]; linarith⟩
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun δ => ‖e‖ * (p.1.2 + δ) + (1 - ‖e‖) * (p'.1.2 + δ) + (Fintype.card α + (P ∪ Conds.ofTuple s (fun k => mix (ρ e) (p.1.1 k) (p'.1.1 k)) o).ncard) * ((s.card + 1) * (2 * δ)))
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ pos => ?_)
    obtain ⟨ψ, c, k⟩ := hall_limit (pure ()) (fun b _ => (_root_.cond b p p').2) pos
    refine ((linear_evens f g ψ).gain_le u _ o).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (c.loss_le ..) (by positivity)))
    rw [← pair_kernel, key]; gcongr; exacts [k true, k false]
  · obtain ⟨ψ, c, h⟩ := hall_limit U (fun k i => (l k i).2) pos
    exact ⟨⟨ψ, c⟩, fun k => (h k).mono fun _ _ => by linarith⟩

end GaussianVarieties.Marked
