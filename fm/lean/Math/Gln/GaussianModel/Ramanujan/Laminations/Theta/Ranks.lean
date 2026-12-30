import Gln.GaussianModel.Ramanujan.Laminations.Theta.Kernel
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Functor
import Gln.GaussianModel.Ramanujan.Sheaf.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Sheaf.SectionsNearSet
import Gln.GaussianModel.Ramanujan.Sheaf.RayOfDegrees

noncomputable section

namespace RamanujanBound.Variety

open CategoryTheory GrMod Theta Filter Topology TensorProduct

variable {k K : Type} [Field k] [Field K] {X Y : Variety k} [X.Projective] {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ℕ} {g : X.G} {I : Ideal X.A}

theorem Mod.H_eq_bot_of_killed {M : X.Mod} {s : ι → X.A} {d : X.G} (hs : ∀ i, s i ∈ X.deg d)
    (no : X.irr ≤ (Ideal.span (.range s) ⊔ Module.annihilator X.A M).radical) {r : ℕ} (top : ∀ i ≥ r, ∀ c : X.H i M, c = 0) (n : ℕ) (g : X.G)
    (h : ∀ m ≤ n * (r + 1), ∀ i j, ∀ c ∈ (M.H (j + 1)).deg (g - m • d), s i • c = 0) (j : ℕ) (l : r ≤ j + n) : (M.H (j + 1)).deg g = ⊥ := by
  induction n generalizing g j with
  | zero => exact (Submodule.eq_bot_iff _).2 fun c _ => top _ (by omega) c
  | succ n ih =>
    let _ := LinearOrder.lift' _ (Fintype.equivFin ι).injective
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    obtain ⟨v, hv, rfl⟩ := KoszulExact.exists_sum (koszulExact_H' (s := fun i => ⟨d, s i, hs i⟩) no
      (fun i q _ _ => .of_eq_bot fun T _ => absurd T.card_le_univ (by omega)) fun i q _ _ => .of_eq_bot fun T _ => by
        obtain big | small := le_or_gt r i
        · exact (Submodule.eq_bot_iff _).2 fun c _ => top _ big c
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
        obtain ⟨e, E⟩ := Nat.exists_eq_add_of_le T.card_le_univ
        convert ih (g - e • d) (fun m l => by rw [sub_sub, ← add_smul]; exact h _ (by rw [add_one_mul]; omega)) i (by omega) using 2
        simp only [Finset.sum_const, Finset.card_univ, E]; module) hc
    exact Finset.sum_eq_zero fun i _ => h 1 (by rw [add_one_mul]; omega) i j _ (by simpa using hv i)

namespace RootFrames

structure Dual (F : X.RootFrames κ ι I Q g) where
  G : X.Mod
  [finite : Module.Finite X.A G]
  ev : ι × κ → G →ₗ[X.A] X.A
  co : ι × κ → G
  ev_mem (w) : ev w ∈ G.homDeg X.O F.a
  co_mem (v) : co v ∈ G.deg F.a
  sum (i m) : ∑ α, ev (i, α) m • co (i, α) = F.s i • m
  ev_co (w v) : ev w (co v) = (F.frame v.1).θ v.2 (F.vec w)

attribute [instance] Dual.finite

instance (F : X.RootFrames κ ι I Q g) : Nonempty F.Dual := by
  let M : X.Mod := .pi fun _ : ι × κ => X.O.twist F.a
  let co (v : ι × κ) : ι × κ → X.A := fun w => (F.frame v.1).θ v.2 (F.vec w)
  have mem (v) : co v ∈ M.deg F.a := fun w _ => RootFrame.θ_mem _ _ (RootFrame.v_mem ..)
  have := M.homog_span (s := .range co) (Set.forall_mem_range.2 fun v => ⟨_, mem v⟩)
  refine ⟨M.sub (.span X.A (.range co)), fun w => .proj w ∘ₗ Submodule.subtype _, fun v => ⟨co v, Submodule.subset_span ⟨v, rfl⟩⟩,
    fun w _ _ h => h w trivial, mem, fun i ⟨m, h⟩ => Subtype.ext (funext fun w => ?_), fun _ _ => rfl⟩
  suffices ∀ m ∈ Submodule.span X.A (.range co), ∑ α, m (i, α) * co (i, α) w = F.s i * m w by
    rw [Submodule.coe_sum]; exact (Finset.sum_apply (M := fun _ => X.A) ..).trans (this m h)
  intro m h
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp [add_mul, mul_add, Finset.sum_add_distrib, a, b]
  | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a, mul_left_comm]
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    simpa only [map_sum, RootFrame.θ_mul, mul_comm (co v _)] using congrArg ((F.frame v.1).θ v.2) ((F.frame i).sum_θ ((F.frame w.1).v_mem w.2))

namespace Dual

def frame {F : X.RootFrames κ ι I Q g} (G : F.Dual) (i : ι) : G.G.Frame ⟨_, _, (F.frame i).s_mem⟩ κ :=
  ⟨fun _ => F.a, fun α => G.co (i, α), fun α => G.ev (i, α), fun _ => G.co_mem _, fun _ => by simpa using G.ev_mem _, G.sum i,
    fun α => (G.ev_co ..).trans ((F.frame i).θ_self α), fun h => (G.ev_co ..).trans ((F.frame i).θ_ne h.symm)⟩

variable {Γ : Type} [Group Γ] {C : X.Covering Γ} {F : X.RootFrames κ ι C.I Q g} (G : F.Dual) (V : C.Compact)

@[simps piece] def times : C.Compact := ⟨V.piece, V.V.tensor G.G, fun _ h => V.supp_le (supp_tensor_subset h).1⟩

def out (w : ι × κ) : (G.times V).V →ₗ[X.A] V.V := (TensorProduct.rid X.A _).toLinearMap ∘ₗ (G.ev w).lTensor _

def into (v : ι × κ) : V.V →ₗ[X.A] (G.times V).V := (TensorProduct.mk X.A _ _).flip (G.co v)

theorem out_mem (w) : G.out V w ∈ (G.times V).V.homDeg V.V F.a := fun l _ h =>
  (Submodule.span_le (p := (V.V.deg (l + F.a)).comap ((G.out V w).restrictScalars k))).2
    (by rintro _ ⟨a, b, m, hm, n, hn, rfl, rfl⟩; exact V.V.smul_mem' (G.ev_mem w _ _ hn) hm) h

theorem into_mem (v) : G.into V v ∈ V.V.homDeg (G.times V).V F.a := fun _ _ h => Mod.tmul_mem _ _ h (G.co_mem v)

variable {D : Type} [SmallCategory D] [Abelian D] [SemiLength D] (E : X.Sheaf D) [E.RegularNear C.Z]

theorem out_into (w v m) : E.secLin (G.out V w) (E.secLin (G.into V v) m) = (F.frame v.1).θ v.2 (F.vec w) • m := by
  rw [← LinearMap.comp_apply, ← secLin_comp, show G.out V w ∘ₗ G.into V v = G.ev w (G.co v) • .id from rfl, secLin_smul, secLin_id, G.ev_co]; rfl

theorem into_out (i m) : ∑ α, E.secLin (G.into V (i, α)) (E.secLin (G.out V (i, α)) m) = F.s i • m := by
  have : ∑ α, G.into V (i, α) ∘ₗ G.out V (i, α) = F.s i • .id := TensorProduct.ext' fun v m => by
    refine (LinearMap.sum_apply (M := (G.times V).V) ..).trans ?_
    change ∑ α, (G.ev (i, α) m • v) ⊗ₜ[X.A] G.co (i, α) = F.s i • v ⊗ₜ[X.A] m
    simpa [tmul_sum, ← smul_tmul'] using congrArg (v ⊗ₜ[X.A] ·) (G.sum i m)
  have := (map_sum (AddMonoidHom.mk' (E.secLin (V := (G.times V).V) (V' := (G.times V).V)) (by simp)) ..).symm.trans (congrArg _ this)
  simpa [secLin_comp] using congr($this m)

theorem killed {a : X.A} (h : a ∈ Module.annihilator X.A V.V) (m : (E.sec V.V).el) : a • m = 0 := by
  simpa using congr(E.secLin $(show a • (.id : V.V →ₗ[X.A] V.V) = 0 from LinearMap.ext (Module.mem_annihilator.1 h)) m)

theorem kerOn (a : X.G) : KerOn (FreydMitchellEmbedding D) (fun w => E.secHom (G.out V w) a (a + F.a))
    fun i j => (E.sec V.V).act (a + F.a) (a + (F.a + F.a + F.a)) ((F.system (.id X)).r i j) := by
  have S (V : C.Compact) : (E.sec V.V).el.Glues F.s := F.glues (f := .id X) <| 
    (saturated ..).of_killed _ (fun _ => killed V E) (by simpa [supp_eq_zeros] using V.supp_subset)
  have o (w) : G.out V w ∈ (G.times V).V.homDeg V.V (a + F.a - a) := by simpa using G.out_mem V w
  have ext {m n} (h : ∀ w, E.secLin (G.out V w) m = E.secLin (G.out V w) n) : m = n := (S _).ext fun i => by simp only [← G.into_out, h]
  have eq (q : ι × κ → _) : F.Solves (.id X) (fun i => (E.sec V.V).of (FreydMitchellEmbedding D) (a + F.a) (q i)) ↔
      ∀ j, ∑ i, (FreydMitchellEmbedding D).map ((E.sec V.V).act (a + F.a) (a + (F.a + F.a + F.a)) ((F.system (.id X)).r i j)) (q i) = 0 := by
    refine (F.solves_iff ..).trans (forall_congr' fun j => ?_)
    rw [← of_eq_zero, map_sum]
    exact Eq.congr_left (Finset.sum_congr rfl fun i _ => (of_act _ _ ((F.system (.id X)).mem' a i j) _).symm)
  refine ⟨fun w h => (of_eq_zero ..).1 (ext fun i => by rw [← of_secHom _ (o i), h, map_zero, map_zero]), fun w => (eq _).1 fun i v => ?_, fun q h => ?_⟩
  · simp only [of_secHom _ (o _)]
    simpa [out_into] using congrArg (E.secLin (G.out V v)) (G.into_out V E i (of _ _ a w))
  have val (i w) : E.secLin (G.out V w) (∑ α, E.secLin (G.into V (i, α)) (of _ _ _ (q (i, α)))) = F.s i • of _ _ _ (q w) := by
    simp only [map_sum, out_into]; exact (eq q).2 h i w
  obtain ⟨m, e⟩ := (S (G.times V)).glue (fun i => ∑ α, E.secLin (G.into V (i, α)) (of _ _ _ (q (i, α)))) fun i j => ext fun w => by
    rw [map_smul, map_smul, val, val, smul_comm]
  obtain ⟨w, rfl⟩ := (mem_deg ..).1 <| (S _).mem (b := a) (m := m) (fun i => (F.frame i).s_mem) fun i => e i ▸ sum_mem fun α _ => by
    rw [add_comm, ← add_assoc]; exact E.secLin_mem (G.into_mem V _) _ _ (of_mem ..)
  exact ⟨w, fun v => of_injective _ _ _ ((S V).ext fun i => by rw [of_secHom _ (o v), ← map_smul, e, val])⟩

theorem good {r : ℕ} (top : ∀ i ≥ r, ∀ c : X.H i (E.sec (G.times V).V).el, c = 0) {a : X.G}
    (h : ∀ m ≤ r * (r + 1), (E.sec V.V).el.Good (a + (F.a - m • (F.a + F.a)))) : (E.sec (G.times V).V).el.Good a := by
  refine good_of_saturated (saturated ..) fun j => Mod.H_eq_bot_of_killed (fun i => (F.frame i).s_mem) ?_ top r a (fun m l i j c hc => ?_) j (by simp)
  · refine (avoids_univ (s := fun s : {s : X.Form // s.val ∈ Ideal.span (.range F.s) ⊔ Module.annihilator X.A (E.sec (G.times V).V).el} => s.1)).1
      (fun x _ => ?_) |>.trans (Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => s.2)))
    by_cases z : x ∈ C.Z
    · obtain ⟨i, o⟩ := F.covers x z
      exact ⟨⟨⟨_, _, (F.frame i).s_mem⟩, Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)⟩, o⟩
    · obtain ⟨s, o, e⟩ := (G.times V).V.notMem_supp_of_finite.1 fun h => z ((G.times V).supp_subset h)
      exact ⟨⟨s, Ideal.mem_sup_right (Module.mem_annihilator.2 (killed _ E (Module.mem_annihilator.2 e)))⟩, o⟩
  have z (w) : X.mapH (j + 1) (E.secLin (G.out V w)) c = 0 :=
    ((h m l).higher j).le (by convert Mod.mapH_mem (E.secLin_mem (G.out_mem V w)) hc using 2; abel)
  rw [← mapH_lsmul, show LinearMap.lsmul X.A _ (F.s i) = ∑ α, E.secLin (G.into V (i, α)) ∘ₗ E.secLin (G.out V (i, α)) from
    LinearMap.ext fun m => by simp [into_out]]
  simp [mapH_comp, z]

omit [E.RegularNear C.Z] in
theorem rank_colour {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring C 𝒞) (B : 𝒞) (a : X.G) :
    rank ((c.e (G.times V) B).app a) =
      kerRank (fun i j => (E.sec V.V).act (a + F.a) (a + (F.a + F.a + F.a)) ((F.system (.id X)).r i j)) ((c.e V B).app (a + F.a)) := by
  have := c.regular
  refine (G.kerOn V E a).rank_eq fun w => ?_
  have := c.isMap (γ := 1) (V := G.times V) (V' := V) (u := G.out V w) (a := a) (b := a + F.a)
    (by simpa [Covering.Compact.IsMap] using (supp_sub _).trans V.supp_le) (by simpa using G.out_mem V w) B
  rwa [one_smul] at this

end Dual

end RootFrames

namespace Frames

variable {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {p : ℕ} [Fact p.Prime]
  (F : X.Frames p C.I)

def dual (n : ℕ) : (F.level n 0).Dual := Classical.arbitrary _

variable {D : LenCat K} (E : X.Sheaf D) (V : C.Compact)

theorem eventually_good [E.RegularNear C.Z] : ∀ᶠ a in X.large, ∀ n, (E.sec ((F.dual n).times V).V).el.Good a := by
  obtain ⟨r, top⟩ := exists_H_eq_zero (X := X)
  filter_upwards [(Set.finite_Iic (r * (r + 1))).eventually_all.2 fun m _ => (tendsto_add_large (F.a - m • (F.a + F.a))).eventually (E.sec V.V).isRegular]
    with a h n
  exact (F.dual n).good V E (top _) (by rwa [(F.zero n).1])

theorem tendsto_colour {E : X.Sheaf D} (c : E.Colouring C 𝒞) (V : C.Compact) (B : 𝒞) (f : Map Y X) {D' : ℕ → LenCat K}
    (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹) {M : Y.Sheaf D} (u : M ⟶ M) {b : Y.G} (φ : ∀ a, M.obj (b + f.deg a) ≅ (E.sec V.V).obj a)
    (act : ∀ a a', ∀ x ∈ X.deg (a' - a), M.act _ _ (f.ring x) ≫ (φ a').hom = (φ a).hom ≫ (E.sec V.V).act a a' x)
    (col : ∀ a, u.app _ ≫ (φ a).hom = (φ a).hom ≫ (c.e V B).app a) (a : X.G) :
    Tendsto (fun n => (((p : ℝ) ^ n) ^ X.dim)⁻¹ * rank ((c.e ((F.dual n).times V) B).app a)) (hyperfilter ℕ)
      (𝓝 (rank (((F.theta f T).map u).app (b + f.deg a)))) := by
  refine (F.tendsto_rank f T u _).congr fun n => ?_
  rw [termMap, System.rank_map_eq_mul_kerRank, (F.dual n).rank_colour V E c]
  have (l l' b₁ b₂) (e : b + f.deg l = b₁) (e' : b + f.deg l' = b₂) (m : ∀ i j, ((F.level n 0).system (.id X)).r i j ∈ X.deg (l' - l)) :
      kerRank (fun i j => M.act b₁ b₂ (((F.level n 0).system f).r i j)) (u.app b₁) =
        kerRank (fun i j => (E.sec V.V).act l l' (((F.level n 0).system (.id X)).r i j)) ((c.e V B).app l) := by
    subst e e'; exact kerRank_congr (φ l) (φ l') (fun i j => act _ _ _ (m i j)) (col l)
  rw [this (a + (F.level n 0).a) (a + ((F.level n 0).a + (F.level n 0).a + (F.level n 0).a)) _ _ (by simp [add_assoc]) (by simp [add_assoc])
    (((F.level n 0).system (.id X)).mem' a)]

end Frames

end RamanujanBound.Variety
