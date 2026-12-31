import Gln.GaussianModel.Ramanujan.Laminations.Germs.Vanishing

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {Γ Δ : Type} [Group Γ] [Group Δ] {M N P M' N' P' B B' : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup M'] [Module Y.A M']
  [AddCommGroup N'] [Module Y.A N'] [AddCommGroup P'] [Module Y.A P'] [Ring B] [Algebra X.A B] [Ring B'] [Algebra Y.A B']

namespace Covering

structure Arrow (D : Y.Covering Δ) (C : X.Covering Γ) extends Map Y X where
  group : Δ →* Γ
  order : ℕ
  pow_le : (C.I.map ring * Y.irr) ^ order ≤ D.I
  move_eq {y z} : y ∈ D.Z → y ≤ z → group (D.move y z) = C.move (toMap.pt y) (toMap.pt z)

variable (C : X.Covering Γ)

abbrev arrow (f : Map Y X) : (C.comap f).Arrow C := ⟨f, .id _, 1, (pow_one _).trans_le (Ideal.mul_le_inf.trans inf_le_left), fun _ _ => rfl⟩

abbrev arrowFst (C' : X.Covering Δ) : (C.inf C').Arrow C :=
  ⟨.id X, .fst .., 1, (pow_one _).trans_le (Ideal.mul_le_inf.trans (inf_le_left.trans ((Ideal.map_id _).trans_le le_sup_left))), by simp⟩

abbrev arrowSnd (C' : X.Covering Δ) : (C.inf C').Arrow C' :=
  ⟨.id X, .snd .., 1, (pow_one _).trans_le (Ideal.mul_le_inf.trans (inf_le_left.trans ((Ideal.map_id _).trans_le le_sup_right))), by simp⟩

namespace Arrow

variable {C} {D : Y.Covering Δ} (f : D.Arrow C) (y : Y.Point) (n : ℕ)

variable {y} in
theorem mem_Z (h : y ∈ D.Z) : f.pt y ∈ C.Z :=
  f.le_pt.2 ((y.isPrime.mul_le.1 (y.isPrime.le_of_pow_le (f.pow_le.trans h))).resolve_right y.relevant)

theorem exists_germMap : ∃ u : (f.pt y).Germ (C.I ^ (f.order * n)) →+* y.Germ (D.I ^ n), ∀ a, u (algebraMap X.A _ a) = algebraMap Y.A _ (f.ring a) := by
  let u : Localization (f.pt y).forms →+* y.Germ (D.I ^ n) := IsLocalization.lift (M := (f.pt y).forms) (g := (algebraMap Y.A _).comp f.ring) <| by
    rintro ⟨_, s, hs, rfl⟩; exact Point.isUnit_germ (s := f.form s) (mt (f.mem_pt s.mem).2 hs)
  have e a : u (algebraMap X.A _ a) = algebraMap Y.A _ (f.ring a) := IsLocalization.lift_eq ..
  refine ⟨Ideal.Quotient.lift _ u ((Ideal.map_le_iff_le_comap (K := RingHom.ker u)).2 fun a ha => (e a).trans ?_), e⟩
  obtain ⟨t, i, ht⟩ := y.exists_form
  rw [← ((Point.isUnit_germ (J := D.I ^ n) ht).pow (f.order * n)).mul_left_eq_zero, ← map_pow, ← map_mul]
  refine Point.algebraMap_germ (Ideal.pow_right_mono f.pow_le n ?_)
  rw [← pow_mul, mul_pow, ← Ideal.map_pow]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.pow_mem_pow i _)

def germMap : (f.pt y).Germ (C.I ^ (f.order * n)) →+* y.Germ (D.I ^ n) := (f.exists_germMap y n).choose

@[simp] theorem germMap_algebraMap (a) : f.germMap y n (algebraMap X.A _ a) = algebraMap Y.A _ (f.ring a) := (f.exists_germMap y n).choose_spec a

variable (l : M →ₛₗ[f.ring] M') (l' : N →ₛₗ[f.ring] N') (l'' : P →ₛₗ[f.ring] P')

def pullAt : (f.pt y).Germ (C.I ^ (f.order * n)) ⊗[X.A] M →ₛₗ[f.ring] y.Germ (D.I ^ n) ⊗[Y.A] M' :=
  TensorProduct.map ⟨⟨f.germMap y n, map_add _⟩, by simp [Algebra.smul_def]⟩ l

@[simp] theorem pullAt_tmul (c m) : f.pullAt y n l (c ⊗ₜ m) = f.germMap y n c ⊗ₜ l m := rfl

def pull : C.Germs M →ₛₗ[f.ring] D.Germs M' where
  toFun φ y n δ := f.pullAt y n l (φ (f.pt y) (f.order * n) (f.group δ))
  map_add' _ _ := by funext y n δ; exact map_add ..
  map_smul' _ _ := by funext y n δ; exact LinearMap.map_smulₛₗ ..

theorem pull_apply (φ δ) : f.pull l φ y n δ = f.pullAt y n l (φ (f.pt y) (f.order * n) (f.group δ)) := rfl

@[simp] theorem pull_toGerms (m) : f.pull l (C.toGerms m) = D.toGerms (l m) := by funext y n δ; simp [pull_apply]

theorem shift_pull (δ φ) : D.shift δ (f.pull l φ) = f.pull l (C.shift (f.group δ) φ) := by funext y n γ; simp [pull_apply]

theorem pull_bind {σ : M →ₗ[X.A] C.Germs N} {τ : M' →ₗ[Y.A] D.Germs N'} (h : ∀ m, τ (l m) = f.pull l' (σ m)) (φ) :
    f.pull l' (C.bind σ φ) = D.bind τ (f.pull l φ) := by
  funext y n δ; simp only [pull_apply, bind_apply]
  induction φ (f.pt y) (f.order * n) (f.group δ) using germ_induction with
  | one m => simp [h, pull_apply]
  | smul s z h e => exact (Point.germ_cancel (s := f.form s) (mt (f.mem_pt s.mem).2 h)).1 (by simpa using e)

theorem pull_mapGerms {u : M →ₗ[X.A] N} {v : M' →ₗ[Y.A] N'} (h : ∀ m, v (l m) = l' (u m)) (φ) :
    f.pull l' (C.mapGerms u φ) = D.mapGerms v (f.pull l φ) := by
  simp only [mapGerms_eq_bind]; exact f.pull_bind l l' (by simp [h]) φ

theorem pull_mulGerms {u : M →ₗ[X.A] N →ₗ[X.A] P} {v : M' →ₗ[Y.A] N' →ₗ[Y.A] P'} (h : ∀ m n, v (l m) (l' n) = l'' (u m n)) (φ ψ) :
    f.pull l'' (C.mulGerms u φ ψ) = D.mulGerms v (f.pull l φ) (f.pull l' ψ) := by
  rw [mulGerms_eq_bind, mulGerms_eq_bind]
  refine f.pull_bind l l'' (fun m => ?_) φ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, mulGerms_toGerms, f.pull_mapGerms l' l'' (h m)]

theorem pull_mul (l : B →ₛₗ[f.ring] B') (h : ∀ a b, l (a * b) = l a * l b) (φ ψ) : f.pull l (φ * ψ) = f.pull l φ * f.pull l ψ := by
  simp only [mul_eq_mulGerms]; exact f.pull_mulGerms l l l (fun a b => (h a b).symm) φ ψ

theorem pull_mem {M : X.Mod} {M' : Y.Mod} {l : M →ₛₗ[f.ring] M'} (hl : ∀ g, ∀ m ∈ M.deg g, l m ∈ M'.deg (f.deg g)) {φ g} (hφ : φ ∈ C.formal M g) :
    f.pull l φ ∈ D.formal M' (f.deg g) := fun y n γ => by
  obtain ⟨s, hs, m, hm, e⟩ := hφ (f.pt y) (f.order * n) (f.group γ)
  refine ⟨f.form s, mt (f.mem_pt s.mem).2 hs, l m, by simpa using hl _ m hm, fun x z a i b δ d => ?_⟩
  rw [← pull_toGerms, Map.form_val, ← LinearMap.map_smulₛₗ]
  exact congrArg (f.pullAt x i l) (e _ (f.mem_Z z) (f.pt_mono a) _ (Nat.mul_le_mul_left _ b) _ (by rw [← d, map_mul, f.move_eq z a]))

theorem pull_mem_vanish {T : C.Piece} {U : D.Piece} (h : ∀ y δ, (y, δ) ∈ U.pts → (f.pt y, f.group δ) ∈ T.pts) {J φ} (v : φ ∈ C.vanish M T J) :
    f.pull l φ ∈ D.vanish M' U (J.map f.ring) := mem_vanish.2 fun y δ p n =>
  (Submodule.smul_le (P := (J.map f.ring • ⊤ : Submodule Y.A _).comap (f.pullAt y n l))).2
    (fun a ha z _ => by rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]; exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial)
    (mem_vanish.1 v _ _ (h y δ p) _)

end Arrow

end Covering

namespace Map

variable {Y : Variety k} (f : Map Y X) [h : f.Linear] (V : Type) [AddCommGroup V] [Module k V]

def const : X.A ⊗[k] V →ₛₗ[f.ring] Y.A ⊗[k] V where
  __ := ((⟨f.ring, h.commutes⟩ : X.A →ₐ[k] Y.A).toLinearMap.rTensor V).toAddHom
  map_smul' a m := by induction m <;> simp_all [smul_tmul']

variable {V}

@[simp] theorem const_tmul (a : X.A) (v : V) : f.const V (a ⊗ₜ v) = f.ring a ⊗ₜ v := rfl

theorem const_mem (g m) (hm : m ∈ X.constDeg V g) : f.const V m ∈ Y.constDeg V (f.deg g) :=
  constDeg_induction hm (fun _ ha _ => tmul_mem_constDeg (f.map_mem ha) _) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem const_mul {R : Type} [Ring R] [Algebra k R] (a b) : f.const R (a * b) = f.const R a * f.const R b :=
  map_mul (Algebra.TensorProduct.map (⟨f.ring, h.commutes⟩ : X.A →ₐ[k] Y.A) (.id k R)) a b

theorem baseChange_const {V' : Type} [AddCommGroup V'] [Module k V'] (l : V →ₗ[k] V') (m) :
    l.baseChange Y.A (f.const V m) = f.const V' (l.baseChange X.A m) := by induction m <;> simp [*]

end Map

end RamanujanBound.Variety
