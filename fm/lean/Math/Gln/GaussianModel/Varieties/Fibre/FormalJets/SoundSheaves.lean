import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter Module Contract Finset TensorProduct
open CategoryTheory hiding Mod

variable {A ι : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {S : Blocks} {X : Variety A} [e : Embedded X S] [base : Base X] {u s : S.ι → ℕ} {a b d : ℕ}
  [Fintype ι] {M : X.Mod}

theorem Models.short {E : Set (ι → X.A)} {ν : M ⟶ _} (h : Models u a E ν) (R : Roomy X a) (pos : ∀ i, 0 < u i) : ∃ (C : X.Mod) (π : _ ⟶ C), Nice C ∧ e.Short ν π := by
  have P := (nice_line (R.line pos)).pi ι
  have ex := ν.hom.exact_map_mkQ_range
  have good : e.GoodFrom (Mod.coker ν) 0 := fun v => Mod.good₃ (g := Mod.toQuot _ _) h.inj ex (Submodule.mkQ_surjective _) (h.nice.good v) (P.good v)
  refine ⟨_, Mod.toQuot _ ν.hom.range, ⟨inferInstance, good, fun {g m r} c k n z => (good.at (by simpa)).eq_zero k (mem_torsion_iff_forms.2 fun x => ?_)⟩,
    h.nice.good, P.good, good, ex.apply_apply_eq_zero, .of_exact h.inj ex (Submodule.mkQ_surjective _)⟩
  obtain ⟨⟨f, k, rfl⟩, b, y, hy, ny⟩ := k, ((e.polarises pos).ample x (-g)).exists
  have mem (i : ι) : (y • f) i ∈ X.deg ((b + a) • e.unit u) := X.mul_mem hy (Mod.mem_pi.1 ‹f ∈ _› i) (by module)
  exact ⟨⟨_, y, hy⟩, ny, (ex (y • f)).2 ((h.iff b mem).1 (h.sat b mem n ((h.iff b (Submodule.smul_mem _ r <| mem ·)).2
    ((ex (r • y • f)).1 ((smul_comm r y (ν.hom.range.mkQ f)).trans (smul_eq_zero_of_right y z))))))⟩

variable (X u ι) in
theorem exists_toJet (g : X.G) : letI P := Mod.pi fun _ : ι => X.O.twist g
    ∃ Θ : (ι → X.A ⊗[A] X.A) →ₗ[A] (thicken (.id X) (e.thick u)).obj P, (∀ t, Θ t = 0 ↔ ∀ i, t i ∈ e.thick u) ∧
      ∀ (v : ι → X.A) c, Θ (v · ⊗ₜ c) = (X.fst X).ring c • toThickening₂ P (.id X) (e.thick u) v := by
  classical
  let Φ := thicken (.id X) (e.thick u)
  obtain ⟨θ, val⟩ : ∃ θ : X.A ⊗[A] X.A →ₗ[A] Φ.obj (X.O.twist g), ∀ v c : X.A, θ (v ⊗ₜ c) = (X.fst X).ring c • toThickening₂ (X.O.twist g) (.id X) (e.thick u) v :=
    ⟨(LinearMap.toSpanSingleton (X.prod X).A _ (toThickening₂ (X.O.twist g) (.id X) (e.thick u) (1 : X.A))).restrictScalars A ∘ₗ
      (Algebra.TensorProduct.productMap (X.snd X).alg (X.fst X).alg).toLinearMap, fun v c => (mul_smul ..).trans ((smul_comm ..).trans
        (congrArg _ ((LinearMap.map_smulₛₗ (toThickening₂ (X.O.twist g) ..) v _).symm.trans (congrArg _ (mul_one v)))))⟩
  have zero (t) : θ t = 0 ↔ t ∈ e.thick u := by
    obtain ⟨n, v, c, rfl⟩ := t.exists_sum_tmul_eq
    simp only [map_sum, val]; exact thick_iff (u := u) _ c v
  let ι' (i) := Mod.piIncl (fun _ : ι => X.O.twist g) i
  refine ⟨∑ i, (Φ.map (ι' i)).hom.restrictScalars A ∘ₗ θ ∘ₗ .proj i, fun t => ?_, fun v c => ?_⟩ <;> rw [LinearMap.sum_apply]
  · refine ⟨fun z i => (zero _).1 (.trans ?_ (congr(Φ.map (Mod.piProj _ i) $z).trans (map_zero _))), fun z => sum_eq_zero fun i _ =>
      (congrArg (Φ.map (ι' i)) ((zero _).2 (z i))).trans (map_zero _)⟩
    have (j) (ξ) : Φ.map (Mod.piProj _ i) (Φ.map (ι' j) ξ) = if j = i then ξ else 0 := congr($(Φ.map_comp (ι' j) (Mod.piProj _ i)) ξ).symm.trans <| by
      rw [show ι' j ≫ Mod.piProj _ i = if j = i then 𝟙 _ else 0 by ext; split_ifs with h <;> simp [ι', h]]; split_ifs <;> simp
    exact ((map_sum ..).trans ((sum_congr rfl fun j _ => this j (θ (t j))).trans (by simp))).symm
  · conv_rhs => rw [← univ_sum_single v]
    rw [map_sum, smul_sum]
    exact sum_congr rfl fun i _ => (congrArg (Φ.map (ι' i)) (val ..)).trans (LinearMap.map_smul ..)

theorem pure_of_models {E : Ord X} (R : Roomy X a) (pos : ∀ i, 0 < s i) (h : ∀ n > 0, ∃ M, E.Models a (n • s) M) (l : 2 * a ≤ d) : E.Pure s d := fun n p b lb c lc => by
  obtain ⟨M, ν, h⟩ := h n p
  replace pos (i) : 0 < (n • s) i := Nat.mul_pos p (pos i)
  generalize n • s = u at ν h pos ⊢
  obtain ⟨⟨b, rfl⟩, c, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ b by omega), Nat.exists_eq_add_of_le' (show a ≤ c by omega)
  obtain ⟨C, π, nice, short⟩ := h.short R pos
  obtain ⟨Θ, zero, val⟩ := exists_toJet (Word X u E.word) X u (a • e.unit u)
  have gentle := R.thicken (b := b) pos (by omega)
  have cone := e.mem_cone_prod (e' := e) (g := (c • e.unit u, 0)) |>.2 ⟨e.smul_mem_cone .., zero_mem _⟩
  replace short := gentle.short ⟨h.nice, (nice_line (R.line pos)).pi _, nice, _, _, short⟩ short
  let Φ := thicken (.id X) (e.thick u)
  let β := Contract.basis X u (b + a); let α := Contract.basis X u (c + a)
  obtain ⟨T, hT⟩ : ∃ T : (Index X u (b + a) × Word X u E.word → X.A) →ₗ[A] Word X u E.word → X.A ⊗[A] X.A, ∀ f i, ∑ p, (β p).1 ⊗ₜ[A] f (p, i) = T f i :=
    ⟨.pi fun i => ∑ p, TensorProduct.mk A _ _ (β p).1 ∘ₗ .proj (p, i), by simp⟩
  have expand {f} (m : ∀ w, f w ∈ X.deg ((c + a) • e.unit u)) : T f = ∑ j, fun i => (∑ p, coord α j (f (p, i)) • (β p).1) ⊗ₜ (α j).1 := funext fun i => by
    simp only [← hT, Finset.sum_apply, sum_tmul, smul_tmul]
    exact (sum_comm.trans (sum_congr rfl fun p _ => by rw [← tmul_sum, sum_coord α (m _)])).symm
  rintro f m r ne ⟨x, ⟨mx, hx⟩, y, ⟨-, hy⟩, eq⟩
  have mem : Θ (T f) ∈ (Φ.obj _).deg ((c • e.unit u, 0) + (a • e.unit u, b • e.unit u)) := by
    rw [expand m, map_sum]
    exact sum_mem fun j _ => val .. ▸ Mod.smul_mem' (Φ.obj _) ((X.fst X).map_mem (α j).2) ⟨_, (X.snd X).toPull_mem (M := .pi fun _ => X.O.twist (a • e.unit u))
      (Mod.mem_pi.2 fun _ => X.O.mem_of_eq (sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2) (add_smul ..)), rfl⟩ (Prod.ext ((add_zero _).trans (add_smul ..)) rfl)
  obtain ⟨ξ, k, z⟩ := Mod.exists_preimage (Φ.map ν) mem <| (short.exactAt cone).exact _ mem <| (gentle.nice nice).flat cone ((Φ.map π).map_mem mem) ne <| show r • Φ.map π _ = 0 by
    rw [← LinearMap.map_smul_of_tower, ← Θ.map_smul, ← T.map_smul, ← eq, T.map_add, Θ.map_add, (zero (T y)).2 fun i => hT y i ▸ hy i, add_zero, expand mx, map_sum, map_sum]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨v, z⟩ := (h.iff b fun _ => sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2).1 (hx (coord α j))
    rw [val, ← z, map_smul]; exact smul_eq_zero_of_right _ (short.zero (toThickening₂ M _ _ v))
  obtain ⟨t, mt, first, eq⟩ := thicken_induction (C := fun ξ => ∃ t : _ → X.A, (∀ w, t w ∈ X.deg ((c + a) • e.unit u)) ∧
      (∀ φ : Dual A X.A, (fun i => ∑ p, φ (t (p, i)) • (β p).1) ∈ ν.hom.range) ∧ Θ (T t) = Φ.map ν ξ) k
    (fun x hx v hv => have sum (i) := sum_coord β (Models.mem (ν := ν) (M.mem_of_eq hv (zero_add _)) i)
      ⟨fun w => coord β w.1 (ν v w.2) • x, fun _ => Submodule.smul_mem _ _ (X.O.mem_of_eq hx (add_smul ..).symm),
        fun φ => ⟨φ x • v, (ν.hom.map_smul_of_tower ..).trans (funext fun i => (congrArg (φ x • ·) (sum i)).symm.trans (by simp [smul_sum, smul_smul, mul_comm]))⟩,
        (congrArg Θ (funext fun i => by simp only [← hT, ← smul_tmul, ← sum_tmul, sum])).trans ((val (ν v) x).trans ((Φ.map ν).hom.map_smul _ (toThickening₂ M _ _ v)).symm)⟩)
    fun _ _ ⟨s, p⟩ ⟨t, q⟩ => ⟨s + t, fun w => add_mem (p.1 w) (q.1 w), fun φ => Set.mem_of_eq_of_mem (funext (by simp [add_smul, sum_add_distrib])) (add_mem (p.2.1 φ) (q.2.1 φ)),
      by rw [T.map_add, Θ.map_add, p.2.2, q.2.2, map_add]⟩
  exact ⟨t, ⟨mt, fun φ => (h.iff b fun _ => sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2).2 (first φ)⟩, f - t,
    ⟨fun w => sub_mem (m w) (mt w), fun i => (hT _ i).symm ▸ (zero _).1 (by rw [T.map_sub, Θ.map_sub, eq, z, sub_self]) i⟩, add_sub_cancel ..⟩

theorem sound_of_models {E : Ord X} (R : Roomy X a) (pos : ∀ i, 0 < s i) (h : ∀ n > 0, ∃ M, E.Models a (n • s) M) (l : 2 * a ≤ d) : E.Sound s d := fun v big => by
  suffices _ from ⟨regular_of_models (a := a) this (by omega), pure_of_models R pos this l⟩
  intro n p
  induction v with
  | nil => exact h n p
  | cons c v ih =>
    rw [List.forall_mem_cons] at big
    exact have ⟨_, m⟩ := ih big.2; (R.omega (Nat.mul_pos p <| pos ·) m (l.trans big.1)).imp fun _ => And.left

variable (X) in
theorem eventually_sound : ∀ᶠ a in atTop, ∀ s : S.ι → ℕ, (∀ i, 0 < s i) → (Ord.ofWord X []).Sound s a := have ⟨a, R⟩ := (eventually_roomy X).exists
  (eventually_ge_atTop (2 * a)).mono fun _ l _ pos => sound_of_models R pos (fun _ p => ⟨_, R.unit (Nat.mul_pos p <| pos ·)⟩) l

end GaussianVarieties.Fibre
