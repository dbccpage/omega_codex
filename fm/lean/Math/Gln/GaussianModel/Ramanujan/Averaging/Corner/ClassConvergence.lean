import Gln.GaussianModel.Ramanujan.Averaging.Corner.ChartFactorisation
import Gln.GaussianModel.Ramanujan.Averaging.ClassOperations
import Gln.GaussianModel.Ramanujan.Sheaf.Class
import Gln.GaussianModel.Ramanujan.Cycles.BundleProducts

namespace RamanujanBound.Average.Corner

open CategoryTheory Variety GrMod Filter Topology Covering

variable {k K : Type} [Field k] [Field K] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] [MulAction Γ Ω]
  {𝒞 : Colours Ω} [𝒞.Invariant Γ] {l : P.Point → P.Mod → 𝒞 → ℝ} {x : P.Point} {V W : P.Mod} {p : ℕ} [Fact p.Prime] (F : P.Frames p π.I)

theorem over_tensor (o : V.Over x) (G : P.Mod) [Module.Finite P.A G] : (V.tensor G).Over x :=
  have := o.finite
  ⟨inferInstance, fun a h (v : TensorProduct ..) => by
    induction v <;> simp_all only [smul_add, add_zero, TensorProduct.smul_tmul', o.kills, TensorProduct.zero_tmul]⟩

theorem flatOn_dual (n) : P.FlatOn π.Z (F.dual n).G := fun x z =>
  let ⟨i, o⟩ := (F.level n 0).covers x z
  (FlatOn.pi (S := {x}) fun _ => flatOn_of_flat).of_retract (.pi fun α => (F.dual n).ev (i, α)) (Fintype.linearCombination _ fun α => (F.dual n).co (i, α))
    (by simpa) ((F.dual n).sum i) x rfl

theorem isClass_tensor (h : π.IsClass l) (G : P.Mod) [Module.Finite P.A G] (flat : P.FlatOn π.Z G) : π.IsClass fun x V => l x (V.tensor G) where
  null z o n := h.null z (over_tensor o G) n.tensor_left
  spec c z le o := h.spec c z le (over_tensor o G)
  sup z o := h.sup z (over_tensor o G)
  exact {x U V W} f g z o i e s := funext fun c => by
    have := o.finite
    have a := over_tensor (x := x) (V := U) ⟨.of_injective f.hom i, fun a m v => i (by rw [map_smul, o.kills a m, map_zero])⟩ G
    have b := over_tensor (x := x) (V := W) ⟨.of_surjective g.hom s, fun a m => s.forall.2 fun v => by rw [← map_smul, o.kills a m, map_zero]⟩ G
    have o := over_tensor o G
    obtain ⟨L, add, eq⟩ := h.exists_additive z c
    rw [Pi.add_apply, ← eq x Set.self_mem_Ici _ a, ← eq x Set.self_mem_Ici _ b, ← eq x Set.self_mem_Ici _ o]
    exact add.of_exactOn_supp a.on o.on b.on (Mod.tensorMap f (𝟙 G)) (Mod.tensorMap g (𝟙 G))
      ((InjOn.of_injective i).rTensor (flat.mono fun _ => mem_zeros_of_le z)) ((ExactOn.of_exact e).rTensor G (.of_surjective s))
      ((SurjOn.of_surjective s).rTensor G)

theorem class_congr (h : π.IsClass l) (z : x ∈ π.Z) (o : W.Over x) (e : V ≅ W) : l x V = l x W := by
  rw [h.exact (W := W.sub ⊥) e.hom 0 z o (Function.LeftInverse.injective fun v => congr($e.hom_inv_id v))
    (fun w => iff_of_true rfl ⟨_, congr($e.inv_hom_id w)⟩) fun _ => ⟨0, Subsingleton.elim (α := (⊥ : Submodule P.A W)) ..⟩,
    h.null (V := W.sub ⊥) z ⟨inferInstanceAs (Module.Finite _ (⊥ : Submodule P.A W)), fun _ _ _ => Subsingleton.elim (α := (⊥ : Submodule P.A W)) ..⟩
      (.of_subsingleton (M := (⊥ : Submodule P.A W))), add_zero]

def Converges (l : P.Point → P.Mod → 𝒞 → ℝ) : Prop := ∀ ⦃x⦄ ⦃V : P.Mod⦄, x ∈ π.Z → V.Over x → ∀ c,
  ∃ r, Tendsto (fun n => l x (V.tensor (F.dual n).G) c / ((p : ℝ) ^ n) ^ P.dim) (hyperfilter ℕ) (𝓝 r)

theorem converges {D : LenCat K} {E : P.Sheaf D} (col : E.Colouring π 𝒞) : Converges F col.cls := fun x V z o c => by
  have := col.regular
  obtain ⟨r, S, -, good⟩ := exists_system_large (F.eventually_good E (onClosure z o)) 0
  obtain ⟨d, le⟩ := Finite.exists_le fun j : Fin r => (col.space (onClosure z o) (0 + (j.1 + 1) • S.deg + F.a)).density
  refine ((isCompact_closedBall (0 : ℝ) (2 ^ r * (Fintype.card F.ι * |d|) * 𝒞.mass c)).ultrafilter_le_nhds ((hyperfilter ℕ).map _)
    (le_principal_iff.2 (Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) fun n => ?_))).imp fun _ => And.right
  have pos := Frames.card_pos (p := p) n P.dim
  refine mem_closedBall_zero_iff.2 ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, div_le_iff₀ pos, col.cls_eq z (over_tensor o _)]
  refine (col.abs_euler_le (V := (F.dual n).times (onClosure z o)) c S (d := Fintype.card F.ι * ((p : ℝ) ^ n) ^ P.dim * |d|) (by positivity)
    fun j lt => ⟨good _ j.succ_ne_zero n, Coloured.density_le fun c => ?_⟩).trans_eq (by simp; ring)
  refine ((F.dual n).rank_colour _ _ col c _).trans_le ((kerRank_le ..).trans ?_)
  rw [(F.zero n).1, mul_assoc]
  exact mul_le_mul (by simp) (Coloured.density_le_iff.1 ((le ⟨j, by simpa using lt⟩).trans (le_abs_self d)) c) (rank_nonneg _) (by positivity)

open Classical in
theorem isClass_limit (h : π.IsClass l) (conv : Converges F l) : π.IsClass fun x V c => if x ∈ π.Z ∧ V.Over x then F.limit l x V c else 0 := by
  have t {x} {V : P.Mod} (z : x ∈ π.Z) (o : V.Over x) (c) := tendsto_nhds_limUnder (conv z o c)
  have h (n) := isClass_tensor h _ (flatOn_dual F n)
  refine ⟨fun z o n => funext fun c => ?_, fun {x U V W} f g z o i e s => funext fun c => ?_, fun {x y V} c z le o => ?_, fun {x V c d} z o e => ?_⟩
  · rw [ite_eq_left ⟨z, o⟩]
    exact (tendsto_const_nhds.congr fun e => by simp [(h e).null z o n]).limUnder_eq
  · have := o.finite
    have a : U.Over x := ⟨.of_injective f.hom i, fun a m v => i (by rw [map_smul, o.kills a m, map_zero])⟩
    have b : W.Over x := ⟨.of_surjective g.hom s, fun a m => s.forall.2 fun v => by rw [← map_smul, o.kills a m, map_zero]⟩
    rw [Pi.add_apply, ite_eq_left ⟨z, o⟩, ite_eq_left ⟨z, a⟩, ite_eq_left ⟨z, b⟩]
    exact (((t z a c).add (t z b c)).congr fun n => by rw [(h n).exact f g z o i e s, ← add_div]; rfl).limUnder_eq
  · rw [ite_eq_left ⟨z, o.mono le⟩, ite_eq_left ⟨mem_zeros_of_le z le, o⟩]
    exact congrArg _ (funext fun n => by rw [(h n).spec c z le o])
  · simp only [ite_eq_left (And.intro z o)]
    exact (((t z o c).add (t z o d)).congr fun n => by rw [(h n).sup z o e, ← add_div]).limUnder_eq

variable {A : Type} [Fintype A] (w : A → ℝ) {l : A → P.Point → P.Mod → 𝒞 → ℝ}

theorem isClass_sum (h : ∀ a, π.IsClass (l a)) : π.IsClass (∑ a, w a • l a) :=
  Finset.sum_induction _ _ (fun _ _ => IsClass.add) (by constructor <;> simp) fun a _ => (h a).smul _

theorem converges_sum (h : ∀ a, Converges F (l a)) : Converges F (∑ a, w a • l a) := fun x V z o c =>
  ⟨_, (tendsto_finsetSum .univ fun a _ => (h a z o c).choose_spec.const_mul (w a)).congr fun n => by simp [Finset.sum_div, mul_div_assoc]⟩

end RamanujanBound.Average.Corner
