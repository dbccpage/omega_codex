import Gln.GaussianModel.Ramanujan.Laminations.Germs

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N]
  [Module X.A N] [AddCommGroup P] [Module X.A P] {B B' : Type} [Ring B] [Algebra X.A B] [Ring B'] [Algebra X.A B']

namespace Point

variable {x : X.Point} {J J' : Ideal X.A} {s : X.Form} {a : X.A}

variable (x J) in
def toGerm : Localization x.forms →ₐ[X.A] x.Germ J := Ideal.Quotient.mkₐ X.A _

theorem isUnit_germ (hs : s.val ∉ x.ideal) : IsUnit (algebraMap X.A (x.Germ J) s.val) :=
  (IsLocalization.map_units (Localization x.forms) (⟨_, s, hs, rfl⟩ : x.forms)).map (x.toGerm J)

theorem algebraMap_germ (h : a ∈ J) : algebraMap X.A (x.Germ J) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ h)

theorem smul_germ (h : a ∈ J) (z : x.Germ J ⊗[X.A] M) : a • z = 0 := by rw [← algebraMap_smul (x.Germ J), algebraMap_germ h, zero_smul]

theorem germ_cancel (hs : s.val ∉ x.ideal) {z w : x.Germ J ⊗[X.A] M} : s.val • z = s.val • w ↔ z = w := by
  simpa using (isUnit_germ (J := J) hs).smul_left_cancel (x := z) (y := w)

theorem germ_cancel_mem (hs : s.val ∉ x.ideal) {z : x.Germ J ⊗[X.A] M} :
    s.val • z ∈ (J' • ⊤ : Submodule X.A _) ↔ z ∈ (J' • ⊤ : Submodule X.A _) := by
  refine ⟨fun h => ?_, Submodule.smul_mem _ _⟩
  obtain ⟨u, e⟩ := (isUnit_germ (J := J) hs).exists_left_inv
  have : u • s.val • z ∈ (J' • ⊤ : Submodule X.A _) := Submodule.smul_top_le_comap_smul_top J' (DistribSMul.toLinearMap X.A _ u) h
  rwa [← algebraMap_smul (x.Germ J) s.val, ← mul_smul, e, one_smul] at this

theorem germ_subsingleton [X.Homog J] (h : x ∉ X.zeros J) (z w : x.Germ J ⊗[X.A] M) : z = w := by
  obtain ⟨s, a, b⟩ := Variety.exists_form h
  rw [← germ_cancel b, smul_germ a, smul_germ a]

theorem exists_form_mul (c : x.Germ J) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a, s.val • c = algebraMap X.A _ a := by
  obtain ⟨c, rfl⟩ : ∃ b, x.toGerm J b = c := Ideal.Quotient.mk_surjective c
  obtain ⟨⟨a, _, s, hs, rfl⟩, e⟩ := IsLocalization.surj x.forms c
  exact ⟨s, hs, a, by simpa [Algebra.smul_def, mul_comm] using congrArg (x.toGerm J) e⟩

theorem exists_fraction (z : x.Germ J ⊗[X.A] M) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, s.val • z = 1 ⊗ₜ m := by
  induction z with
  | tmul c m =>
    obtain ⟨s, hs, a, e⟩ := exists_form_mul c
    exact ⟨s, hs, a • m, by rw [smul_tmul', e, Algebra.algebraMap_eq_smul_one, smul_tmul]⟩
  | add z w a b =>
    obtain ⟨⟨s, hs, m, e⟩, t, ht, n, f⟩ := And.intro a b
    exact ⟨s * t, x.isPrime.mul_notMem hs ht, t.val • m + s.val • n, by simp only [tmul_add, tmul_smul, ← e, ← f, Form.val_mul]; module⟩

theorem one_tmul_mem {m : M} : (1 : x.Germ J) ⊗ₜ[X.A] m ∈ (J' • ⊤ : Submodule X.A _) ↔
    ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ ((J ⊔ J') • ⊤ : Submodule X.A M) := by
  constructor
  · intro h
    let L := LocalizedModule x.forms (M ⧸ ((J ⊔ J') • ⊤ : Submodule X.A M))
    let f : M →ₗ[X.A] L := LocalizedModule.mkLinearMap _ _ ∘ₗ Submodule.mkQ _
    have z (a) (ha : a ∈ J ⊔ J') (l : L) : a • l = 0 := by
      induction l using LocalizedModule.induction_on with | _ m s => ?_
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [LocalizedModule.smul'_mk, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top),
        LocalizedModule.zero_mk]
    let g : x.Germ J →ₗ[X.A] M →ₗ[X.A] L := ((J.map (algebraMap X.A (Localization x.forms))).liftQ (LinearMap.toSpanSingleton _ _ f)
      (Ideal.map_le_iff_le_comap.2 fun a ha => LinearMap.ext fun m => by simpa using z a (Ideal.mem_sup_left ha) (f m))).restrictScalars X.A
    have g1 : g 1 = f := one_smul (Localization x.forms) f
    have : f m = 0 := by
      rw [← g1]
      exact Submodule.smul_le (P := (lift g).ker) |>.2 (fun a ha w _ => by simpa using z a (Ideal.mem_sup_right ha) _) h
    obtain ⟨⟨_, s, hs, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff x.forms (LocalizedModule.mkLinearMap x.forms _)).1 this
    exact ⟨s, hs, (Submodule.Quotient.mk_eq_zero _).1 e⟩
  · rintro ⟨s, hs, h⟩
    have := Submodule.smul_top_le_comap_smul_top _ (TensorProduct.mk X.A (x.Germ J) M 1) h
    rwa [Submodule.mem_comap, Submodule.sup_smul, sup_of_le_right (Submodule.smul_le.2 fun a ha z _ => smul_germ ha z ▸ zero_mem _), map_smul,
      germ_cancel_mem hs] at this

theorem one_tmul_eq_zero {m : M} : (1 : x.Germ J) ⊗ₜ[X.A] m = 0 ↔ ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ (J • ⊤ : Submodule X.A M) := by
  simpa using one_tmul_mem (x := x) (J := J) (J' := ⊥) (m := m)

end Point

namespace Covering

variable {C : X.Covering Γ} (δ : Γ) {φ ψ χ : C.Germs M} {x y : X.Point} {n m : ℕ} {γ : Γ}

theorem germ_induction {J : Ideal X.A} {Q : x.Germ J ⊗[X.A] M → Prop} (z) (one : ∀ m, Q (1 ⊗ₜ m))
    (smul : ∀ (s : X.Form) z, s.val ∉ x.ideal → Q (s.val • z) → Q z) : Q z :=
  let ⟨s, h, m, e⟩ := Point.exists_fraction z; smul s z h (e ▸ one m)

theorem germ_subsingleton (h : x ∉ C.Z) (z w : x.Germ (C.I ^ n) ⊗[X.A] M) : z = w := Point.germ_subsingleton (mt x.isPrime.le_of_pow_le h) z w

theorem germs_ext (h : ∀ x ∈ C.Z, ∀ n γ, φ x n γ = ψ x n γ) : φ = ψ := by
  funext x n γ
  by_cases z : x ∈ C.Z
  exacts [h x z n γ, germ_subsingleton z ..]

@[simp] theorem shift_one (φ : C.Germs M) : C.shift 1 φ = φ := by funext x n γ; simp

theorem shift_shift (ε : Γ) (φ : C.Germs M) : C.shift δ (C.shift ε φ) = C.shift (ε * δ) φ := by funext x n γ; simp [mul_assoc]

theorem shift_bind (σ : M →ₗ[X.A] C.Germs N) (φ) : C.shift δ (C.bind σ φ) = C.bind (C.shift δ ∘ₗ σ) (C.shift δ φ) := rfl

theorem shift_mapGerms (l : M →ₗ[X.A] N) (φ) : C.shift δ (C.mapGerms l φ) = C.mapGerms l (C.shift δ φ) := rfl

theorem shift_mul (φ ψ : C.Germs B) : C.shift δ (φ * ψ) = C.shift δ φ * C.shift δ ψ := rfl

theorem mapGerms_eq_bind (l : M →ₗ[X.A] N) (φ) : C.mapGerms l φ = C.bind (C.toGerms ∘ₗ l) φ := by
  funext x n γ; rw [mapGerms_apply, bind_apply]; induction φ x n γ <;> simp [smul_tmul', *]

theorem bind_bind (σ : M →ₗ[X.A] C.Germs N) (τ : N →ₗ[X.A] C.Germs P) (φ) : C.bind τ (C.bind σ φ) = C.bind (C.bind τ ∘ₗ σ) φ := by
  funext x n γ; simp only [bind_apply]; induction φ x n γ <;> simp [bind_apply, *]

theorem mapGerms_bind (σ : M →ₗ[X.A] C.Germs N) (l : N →ₗ[X.A] P) (φ) : C.mapGerms l (C.bind σ φ) = C.bind (C.mapGerms l ∘ₗ σ) φ := by
  rw [LinearMap.ext (mapGerms_eq_bind l), bind_bind]

theorem bind_mapGerms (l : M →ₗ[X.A] N) (τ : N →ₗ[X.A] C.Germs P) (φ) : C.bind τ (C.mapGerms l φ) = C.bind (τ ∘ₗ l) φ := by
  rw [mapGerms_eq_bind, bind_bind]; congr 2; exact LinearMap.ext (by simp)

theorem mapGerms_mapGerms (l : M →ₗ[X.A] N) (l' : N →ₗ[X.A] P) (φ) : C.mapGerms l' (C.mapGerms l φ) = C.mapGerms (l' ∘ₗ l) φ := by
  funext x n γ; exact (LinearMap.lTensor_comp_apply ..).symm

@[simp] theorem mapGerms_id (φ : C.Germs M) : C.mapGerms .id φ = φ := by funext x n γ; simp [mapGerms_apply]

theorem bind_add (σ τ : M →ₗ[X.A] C.Germs N) (φ) : C.bind (σ + τ) φ = C.bind σ φ + C.bind τ φ := by
  funext x n γ; simp only [Pi.add_apply, bind_apply]; induction φ x n γ with
  | tmul => simp
  | add _ _ a b => simp only [map_add, a, b]; exact add_add_add_comm ..

theorem bind_smul (a : X.A) (σ : M →ₗ[X.A] C.Germs N) (φ) : C.bind (a • σ) φ = a • C.bind σ φ := by
  funext x n γ; simp only [Pi.smul_apply, bind_apply]; induction φ x n γ <;> simp [smul_comm a, *]

theorem mapGerms_add (l l' : M →ₗ[X.A] N) (φ) : C.mapGerms (l + l') φ = C.mapGerms l φ + C.mapGerms l' φ := by
  simp only [mapGerms_eq_bind, LinearMap.comp_add, bind_add]

theorem mapGerms_smul (a : X.A) (l : M →ₗ[X.A] N) (φ) : C.mapGerms (a • l) φ = a • C.mapGerms l φ := by
  simp only [mapGerms_eq_bind, LinearMap.comp_smul, bind_smul]

variable (C) in
def mulGerms (β : M →ₗ[X.A] N →ₗ[X.A] P) : C.Germs M →ₗ[X.A] C.Germs N →ₗ[X.A] C.Germs P :=
  .mk₂ X.A (fun φ ψ x n γ => map₂ (LinearMap.mul X.A _) β (φ x n γ) (ψ x n γ)) (by intros; funext x n γ; simp) (by intros; funext x n γ; simp)
    (by intros; funext x n γ; simp) (by intros; funext x n γ; simp)

theorem mulGerms_apply (β : M →ₗ[X.A] N →ₗ[X.A] P) (φ ψ x n γ) :
    C.mulGerms β φ ψ x n γ = map₂ (LinearMap.mul X.A _) β (φ x n γ) (ψ x n γ) := rfl

theorem mulGerms_toGerms (β : M →ₗ[X.A] N →ₗ[X.A] P) (m ψ) : C.mulGerms β (C.toGerms m) ψ = C.mapGerms (β m) ψ := by
  funext x n γ; rw [mulGerms_apply, mapGerms_apply, toGerms_apply]; induction ψ x n γ with
  | tmul => simp
  | add _ _ a b => rw [map_add, map_add, a, b]

theorem mulGerms_flip (β : M →ₗ[X.A] N →ₗ[X.A] P) (φ ψ) : C.mulGerms β.flip ψ φ = C.mulGerms β φ ψ := by
  funext x n γ; simp only [mulGerms_apply]; induction φ x n γ with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | tmul => induction ψ x n γ with
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
    | tmul => simp [mul_comm]

theorem mulGerms_eq_bind (β : M →ₗ[X.A] N →ₗ[X.A] P) (φ ψ) : C.mulGerms β φ ψ = C.bind ((C.mulGerms β).flip ψ ∘ₗ C.toGerms) φ := by
  funext x n γ; rw [mulGerms_apply, bind_apply]
  induction φ x n γ using germ_induction with
  | one m => simp [mulGerms_apply]
  | smul s z h e => exact (Point.germ_cancel h).1 (by simpa using e)

theorem shift_mulGerms (β : M →ₗ[X.A] N →ₗ[X.A] P) (φ ψ) : C.shift δ (C.mulGerms β φ ψ) = C.mulGerms β (C.shift δ φ) (C.shift δ ψ) := rfl

theorem mul_eq_mulGerms (φ ψ : C.Germs B) : φ * ψ = C.mulGerms (.mul X.A B) φ ψ := by
  funext x n γ; simp only [mulGerms_apply, Pi.mul_apply]; induction φ x n γ with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, add_mul, a, b]
  | tmul => induction ψ x n γ with
    | add _ _ a b => simp only [map_add, mul_add, a, b]
    | tmul => simp

@[simp] theorem toGerms_one : C.toGerms (1 : B) = 1 := rfl

theorem toGerms_mul (a b : B) : C.toGerms (a * b) = C.toGerms a * C.toGerms b := by funext x n γ; simp

theorem toGerms_mul_left (b : B) (φ) : C.toGerms b * φ = C.mapGerms (.mulLeft X.A b) φ := by rw [mul_eq_mulGerms, mulGerms_toGerms]; rfl

theorem toGerms_mul_right (b : B) (φ) : φ * C.toGerms b = C.mapGerms (.mulRight X.A b) φ := by
  rw [mul_eq_mulGerms, ← mulGerms_flip, mulGerms_toGerms]; rfl

theorem mapGerms_mul {l : B →ₗ[X.A] B'} (h : ∀ a b, l (a * b) = l a * l b) (φ ψ) : C.mapGerms l (φ * ψ) = C.mapGerms l φ * C.mapGerms l ψ := by
  funext x n γ; simp only [mapGerms_apply, Pi.mul_apply]; induction φ x n γ with
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | tmul => induction ψ x n γ with
    | add _ _ a b => simp only [map_add, mul_add, a, b]
    | tmul => simp [h]

theorem mul_bind {σ τ : M →ₗ[X.A] C.Germs B} {ψ χ : C.Germs B} (h : ∀ m, τ m = ψ * σ m * χ) (φ) : C.bind τ φ = ψ * C.bind σ φ * χ := by
  funext x n γ; simp only [bind_apply, Pi.mul_apply]; induction φ x n γ with
  | add _ _ a b => simp only [map_add, add_mul, mul_add, a, b]
  | tmul => simp [h]

theorem Agree.apply (h : C.Agree y n γ φ ψ) : φ y n γ = ψ y n γ := by
  by_cases z : y ∈ C.Z
  exacts [h y z le_rfl n le_rfl γ (by rw [C.move_self z, mul_one]), germ_subsingleton z ..]

theorem Agree.mono (h : C.Agree y n γ φ ψ) (l : m ≤ n) : C.Agree y m γ φ ψ := fun x z a i b => h x z a i (b.trans l)

theorem Agree.of_le (h : C.Agree y n (γ * C.move x y) φ ψ) (l : x ≤ y) : C.Agree x n γ φ ψ :=
  fun w z a i b δ e => h w z (a.trans l) i b δ (by rw [← e, mul_assoc, C.move_mul z a l])

variable {M N P : X.Mod} {g h l : X.G} {φ : C.Germs M} {ψ : C.Germs N}

theorem shift_mem (hφ : φ ∈ C.formal M g) : C.shift δ φ ∈ C.formal M g := fun y n γ =>
  let ⟨s, hs, m, hm, e⟩ := hφ y n (δ * γ)
  ⟨s, hs, m, hm, fun x z a i b ε d => e x z a i b _ (by rw [mul_assoc, d])⟩

theorem mapGerms_mem {f : M →ₗ[X.A] N} (hf : f ∈ M.homDeg N h) (hφ : φ ∈ C.formal M g) : C.mapGerms f φ ∈ C.formal N (g + h) := by
  rw [mapGerms_eq_bind]; exact bind_mem (fun l m hm => toGerms_mem (hf l m hm)) hφ

theorem mapGerms_hom_mem (f : M ⟶ N) (hφ : φ ∈ C.formal M g) : C.mapGerms f.hom φ ∈ C.formal N g := by
  simpa using mapGerms_mem (h := 0) (f := f.hom) (fun l m hm => by simpa using f.map_mem hm) hφ

theorem mapGerms_const_mem {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (f : V →ₗ[k] V') {φ}
    (hφ : φ ∈ C.formal (X.const V) g) : C.mapGerms (f.baseChange X.A) φ ∈ C.formal (X.const V') g :=
  mapGerms_hom_mem (M := X.const V) (N := X.const V') ⟨f.baseChange X.A, baseChange_mem f⟩ hφ

theorem mulGerms_mem {β : M →ₗ[X.A] N →ₗ[X.A] P} (hβ : ∀ g h, ∀ m ∈ M.deg g, ∀ n ∈ N.deg h, β m n ∈ P.deg (g + h)) (hφ : φ ∈ C.formal M g)
    (hψ : ψ ∈ C.formal N h) : C.mulGerms β φ ψ ∈ C.formal P (g + h) := by
  rw [mulGerms_eq_bind]
  refine bind_mem (fun l m hm => ?_) hφ
  simpa [mulGerms_toGerms, add_comm] using mapGerms_mem (f := β m) (h := l) (fun d n hn => add_comm l d ▸ hβ _ _ m hm n hn) hψ

theorem smul_mem_formal {a : X.A} (ha : a ∈ X.deg h) (hφ : φ ∈ C.formal M g) (e : h + g = l := by first | rfl | abel | module) :
    a • φ ∈ C.formal M l := by
  simpa [mapGerms_smul, ← e, add_comm] using mapGerms_mem (f := a • .id) (h := h) (fun d m hm => M.smul_mem' ha hm) hφ

theorem mul_mem_formal {R : Type} [Ring R] [Algebra k R] {φ ψ : C.Germs (X.A ⊗[k] R)} (hφ : φ ∈ C.formal (X.const R) g)
    (hψ : ψ ∈ C.formal (X.const R) h) (e : g + h = l := by first | rfl | abel | module) : φ * ψ ∈ C.formal (X.const R) l := by
  rw [mul_eq_mulGerms, ← e]
  exact mulGerms_mem (M := X.const R) (N := X.const R) (P := X.const R) (fun _ _ _ a _ b => SetLike.mul_mem_graded (A := X.constDeg R) a b) hφ hψ

end Covering

end RamanujanBound.Variety
