import Gln.GaussianModel.Varieties.Heart.Translation.ThinChainMap

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent Marked
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R V W U ι κ : Type} [OpField R] [Algebra Qbar R] [Fintype ι]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] {Φ : Fields e} {t : S.ι → ℕ}
  (P : Budget R Φ t) (m : ℕ) (b : X.G) (η : ℝ) (Γ : Probe (formed X R) R W) (x : Probe (formed X R) R V) (p : W →ₗ[R] V)

def Lifting : Prop := ∀ B C C' s ψ, Thin P m B C C' s ψ → exc ((C.cycles x 0 b).map (x.mat ((ψ 0).map (· * 1 ⊗ₜ (Φ.F ^ ((m + 1) * P.M))))))
  ((C'.cycles Γ 0 (b + s + ((m + 1) * P.M) • (Φ.γ + 2) • e.step)).map (p.compLeft _)) ≤ (3 * P.D) ^ m * B * η

variable {P m b η Γ x p}

theorem mat_form (f : X.A) (m : Matrix ι κ _) (v) : x.mat (m.map (· * 1 ⊗ₜ f)) v = x.mat m (x.act (op (1 ⊗ₜ f)) <| v ·) :=
  funext (by simp [Probe.mat_apply, ← (central f _).eq])

theorem lifting_zero (h : Γ.Hom x p) (small : rdim R ↥(Γ.deg (b + P.M • (Φ.γ + 2) • e.step + P.z 1) ⊓ p.ker) ≤ η)
    (total : ∀ k : ℕ, ∀ v ∈ x.deg (b - P.g 0 + k • e.step), x.act (op (1 ⊗ₜ (Φ.F ^ P.M))) v ∈ (Γ.deg (b - P.g 0 + k • e.step + P.M • (Φ.γ + 2) • e.step)).map p) :
    Lifting P 0 b η Γ x p := fun B C C' s ψ thin => by
  obtain ⟨Z, π, i, few, deg, w⟩ := thin.thin
  simp only [zero_add, one_mul, pow_zero]
  let A := C.all Γ 0 (b + P.M • (Φ.γ + 2) • e.step) ⊓ (x.mat (C.d 0) ∘ₗ p.compLeft _).ker
  refine (excess_mono₄ ?_ ?_).trans ((excess_map_le₄ (A := A) (B := A ⊓ (Γ.mat (C.d 0 * π)).ker) (g := p.compLeft _ ∘ₗ Γ.mat (ψ 0))).trans ?_)
  · rintro _ ⟨v, ⟨m, z⟩, rfl⟩
    choose k _ _ room using thin.room 0
    replace room i : b + C.tw 0 i = b - P.g 0 + k i • e.step := by rw [← room]; abel
    choose u n w using fun i => total (k i) (v i) (room i ▸ m i trivial)
    replace w : p.compLeft _ u = _ := funext w
    refine ⟨u, ⟨fun i _ => (congrArg Γ.deg (by rw [← room]; abel)).le (n i), ?_⟩, by rw [LinearMap.comp_apply, h.mat, w, mat_form]⟩
    exact (congrArg _ w).trans ((x.mat_comm (fun _ _ v => congr($((central _ _).op.map x.act) v)) v).symm.trans ((congrArg _ z).trans (map_zero _)))
  · rintro _ ⟨u, ⟨m, z : _ = _⟩, rfl⟩
    refine mem_map_of_mem (f := p.compLeft _) ⟨fun j _ => (congrArg Γ.deg (by abel)).le ((thin.mixed 0).mem m.1 j), show _ = _ from ?_⟩
    rw [← Probe.mat_mul, ← thin.comm, w, ← Matrix.mul_assoc, Probe.mat_mul, z, map_zero]
  rw [exc, inf_left_idem]
  refine exc_ker_eq_rdim_map.trans_le ((realModuleDim_mono (A := A.map (Γ.mat (C.d 0 * π))) (B := rows Z (Γ.deg (b + P.M • (Φ.γ + 2) • e.step + P.z 1) ⊓ p.ker)) (map_le_iff_le_comap.2 fun v k j _ =>
    ⟨Mixed.mem (b := fun _ => P.z 1) ((C.mixed _).mul deg) k.1 j, congrFun ((h.mat _ v).trans ((x.mat_mul ..).trans ((congrArg _ k.2).trans (map_zero _)))) j⟩)).trans ?_)
  rw [rdim_submodule_pi_eq_sum]; simpa using mul_le_mul few small realModuleDim_nonneg (zero_le_one.trans thin.one)

theorem Lifting.move (h : Lifting P m b η Γ x p) (T : Move Φ t) : Lifting P (m + 1) b η (Γ.move T.moves') (x.move T.moves') (p.compLeft _) := fun B C C' s ψ thin => by
  obtain ⟨χ, H, thin, w⟩ := thin.step T ((m + 1) * P.M)
  refine (excess_mono₄ ?_ ?_).trans ((excess_map_le₄ (g := (flat R _ V _).symm.toLinearMap)).trans ((h _ _ _ _ _ thin).trans_eq (by ring)))
  · rintro _ ⟨v, k, rfl⟩
    replace k := (C.flat_cycles _).2 k
    refine (mem_map_equiv _).2 ⟨_, k, .trans ?_ (flat_mat ..).symm⟩
    rw [add_one_mul (m + 1), w, Matrix.map_add _ (add_mul · · _), x.mat_add, LinearMap.add_apply, left_eq_add,
      show (moved T.θ (C.d 0) * H).map _ = moved T.θ (C.d 0) * H.map (· * 1 ⊗ₜ (Φ.F ^ ((m + 1) * P.M))) by ext; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc], x.mat_mul]
    exact (congrArg _ k.2).trans (map_zero _)
  rintro _ ⟨_, ⟨u, k, rfl⟩, rfl⟩
  exact ⟨Function.curry u, (C'.flat_cycles _).1 ((congrArg ((C'.move T.moves').cycles Γ 0) (by module)).le k), rfl⟩

theorem Lifting.iso (h : Lifting P m b η Γ x p) {y : Probe _ R U} {f} (i : x.Iso y f) : Lifting P m b η Γ y (f ∘ₗ p) := fun B C C' s ψ thin => by
  refine (excess_mono₄ ?_ (Submodule.map_comp (p.compLeft (C'.V 0)) (f.compLeft _) _).ge).trans ((excess_map_le₄ (g := f.compLeft _)).trans (h _ _ _ _ _ thin))
  rintro _ ⟨v, ⟨k, z⟩, rfl⟩
  choose u n w using fun j => i.onto _ (k j trivial)
  obtain rfl : f.compLeft _ u = v := funext w
  exact ⟨_, ⟨u, ⟨fun j _ => n j, (map_eq_zero_iff (f.compLeft _) i.inj.comp_left).1 ((i.mat ..).trans z)⟩, rfl⟩, i.mat ..⟩

end GaussianVarieties.Heart
