import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Spectral.Main

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MulOpposite Matrix
open MvPowerSeries (C)

variable {E R ι κ : Type} [VField E] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ]

abbrev Sub (ι E : Type) [VField E] := Submodule (𝒪 E)ᵐᵒᵖ (MvPowerSeries ι (𝒪 E))

theorem smul_eq (c : (𝒪 E)ᵐᵒᵖ) (f : MvPowerSeries ι (𝒪 E)) : c • f = f * C c.unop :=
  MvPowerSeries.ext fun n => (MvPowerSeries.coeff_mul_C n f _).symm

def sub (I : RIdeal (MvPowerSeries ι (𝒪 E))) : Sub ι E := ⟨I.toAddSubmonoid, fun c f h => smul_eq c f ▸ RIdeal.mul_mem (I := I) h _⟩

@[simp] theorem mem_sub {I : RIdeal (MvPowerSeries ι (𝒪 E))} {f} : f ∈ sub I ↔ f ∈ I := .rfl
@[simp] theorem sub_le {I J : RIdeal (MvPowerSeries ι (𝒪 E))} : sub I ≤ sub J ↔ I ≤ J := .rfl
theorem sub_inf (I J : RIdeal (MvPowerSeries ι (𝒪 E))) : sub (I ⊓ J) = sub I ⊓ sub J := rfl

theorem along_eq (G : Gauge (𝒪 E)ᵐᵒᵖ) (I J : RIdeal (MvPowerSeries ι (𝒪 E))) : G.along C I J = G (sub I) (sub J) :=
  G.comap_apply (φ := (C (σ := ι) (R := 𝒪 E)).op) (M := MvPowerSeries ι (𝒪 E)) ⟨.id _, smul_eq⟩ (X := sub I) (fun _ h => Submodule.mem_sup_left h)
    fun y h => ⟨y, h, show y - y ∈ J by simp⟩

structure Model (θ : Act R (MvPowerSeries ι (𝒪 E))) (I : Sub ι E) where
  {κ : Type}
  [fintype : Fintype κ]
  ρ : Act R (𝒪 E)
  j : MvPowerSeries ι (𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E
  ker (f) : j f = 0 ↔ f ∈ I
  onto (r : κ → 𝒪 E) : ∃ f, ∀ k, j f k = ρ 1 * r k
  frame : Frame
  act {a} : a ⫫ frame → ∀ f k, j (θ a * f) k = ρ a * j f k

structure Lat (θ : Act R (MvPowerSeries ι (𝒪 E))) (I : Sub ι E) : Prop where
  out : Nonempty (Model θ I)

variable {θ : Act R (MvPowerSeries ι (𝒪 E))} {I J : Sub ι E}

theorem Lat.of_matrix [Fintype κ] [DecidableEq κ] (τ : Act R (Matrix κ κ (𝒪 E))) (j : MvPowerSeries ι (𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E)
    (ker : ∀ f, j f = 0 ↔ f ∈ I) (onto : ∀ r, ∃ f, j f = τ 1 *ᵥ r) (z : γ) (act : ∀ a, a ⫫ z → ∀ f, j (θ a * f) = τ a *ᵥ j f) : Lat θ I := by
  cases isEmpty_or_nonempty κ
  · exact ⟨⟨0, j, ker, fun _ => ⟨0, isEmptyElim⟩, default, fun _ _ => isEmptyElim⟩⟩
  obtain ⟨e, P, F, p⟩ : ∃ (e : 𝒪 E) (P : Mx.Packing e κ), P.Full ∧ ∀ i, P.inj i ⫫ τ ∧ P.proj i ⫫ τ := by
    obtain ⟨e, P, -, -, F, -, p⟩ := Mx.exists_full (Const E) κ τ
    exact ⟨_, P.map (𝒪.ofConst E), F.map _, fun i => (p i).imp (NHom.apart _) (NHom.apart _)⟩
  obtain ⟨ρ, -, h⟩ := τ.exists_packed (z := ()) (u := fun i j => P.inj i * P.proj j)
    (fun i j k l => by rw [mul_assoc, ← mul_assoc (P.proj j), P.proj_mul_inj]; split <;> simp)
    (pi_apart.2 fun i => pi_apart.2 fun j => mul_apart (p i).1 (p j).2) apart_unit apart_unit
  have c (a) (k : a ⫫ (ρ, τ, P.inj, P.proj)) (r i) : (P.swap *ᵥ τ a *ᵥ r) i = ρ a * (P.swap *ᵥ r) i := by
    obtain ⟨k₁, k₂, k₃, k₄⟩ := by simpa only [apart_prod] using k
    have c (i j l) : Commute (P.inj l) (τ a i j) ∧ Commute (P.proj l) (τ a i j) :=
      ⟨((Act.apply_apart (p l).1.symm (k₃.symm.apply l).symm).entry i j).symm.comm, ((Act.apply_apart (p l).2.symm (k₄.symm.apply l).symm).entry i j).symm.comm⟩
    have e : Mx.pack P P (τ a) = ρ a := by
      rw [h a k₁ k₂ (pi_apart.2 fun i => pi_apart.2 fun j => mul_apart (k₃.symm.apply i) (k₄.symm.apply j)).symm]
      simp only [Mx.pack, mul_assoc, (c _ _ _).2.eq]
    rw [← mulVec_diagonal (fun _ => ρ a), ← e, ← P.swap_conj c]; simp [mul_assoc, F.swap_swap]
  obtain ⟨w, l⟩ := exists_frame (z, ρ, τ, P.inj, P.proj)
  refine ⟨⟨ρ, Mx.lin P.swap ∘ₗ j, fun f => ?_, fun r => ?_, w, fun k f i => ?_⟩⟩
  · rw [← ker]; exact ⟨fun h => by simpa [F.swap_swap] using congrArg (P.swap *ᵥ ·) h, by simp +contextual⟩
  · obtain ⟨f, e⟩ := onto (P.swap *ᵥ r)
    exact ⟨f, fun i => by rw [LinearMap.comp_apply, Mx.lin_apply, e, c 1 one_apart]; simp [F.swap_swap]⟩
  · have k := apart_prod.1 (l.of_frame k)
    rw [LinearMap.comp_apply, Mx.lin_apply, act _ k.1, c _ k.2]; rfl

def rem [Fintype κ] {I : RIdeal (MvPowerSeries ι (𝒪 E))} {e : κ → 𝒪 E} {b} (h : IsBasisMod C I e b) :
    MvPowerSeries ι (𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E := ⟨h.rem.toAddHom, fun c f => funext fun k => by rw [smul_eq]; exact h.rem_mul ..⟩

@[simp] theorem rem_apply [Fintype κ] {I : RIdeal (MvPowerSeries ι (𝒪 E))} {e : κ → 𝒪 E} {b} (h : IsBasisMod C I e b) (f) : rem h f = h.rem f := rfl

theorem Lat.of_basis [θ.Unital] [Fintype κ] {I : RIdeal (MvPowerSeries ι (𝒪 E))} {e : κ → 𝒪 E} {b} [Countable ι] (h : IsBasisMod C I e b) {S}
    (l : Lies S I) (z : γ) (s : ∀ a, a ⫫ z → θ a ∈ RIdeal.stab I) : Lat θ (sub I) := by
  classical
  obtain ⟨w, k⟩ := Act.exists_frame_of_lies l
  obtain ⟨τ, -, o, t⟩ := h.exists_act (z := ()) (by simp) (Act.preserves_of_apart z s) (by simpa using (k.of_frame apart_unit.symm).symm)
  refine .of_matrix τ (rem h) (fun _ => h.rem_eq_zero) (fun r => ⟨∑ i, b i * C (r i), funext fun i => ?_⟩) (z, θ, w, e, b, τ) fun a p f => ?_
  · rw [rem_apply, h.rem_eq (r := r) (by simp), o]; simp [mulVec_diagonal]
  · have : a ⫫ I := k.of_frame (by apart!)
    rw [t a (by apart!) (by apart!)]; exact h.rem_stab (s a (by apart!)) f

namespace Model

attribute [instance] fintype
variable (m : Model θ I)

open Classical in
def basis (k : m.κ) : MvPowerSeries ι (𝒪 E) := (m.onto (Pi.single k 1)).choose

open Classical in
theorem j_basis (k l) : m.j (m.basis k) l = if l = k then m.ρ 1 else 0 := by
  rw [basis, (m.onto _).choose_spec]; simp [Pi.single_apply]

def lift : (m.κ → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] MvPowerSeries ι (𝒪 E) where
  toFun r := ∑ k, op (r k) • m.basis k
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c r := by simp [Finset.smul_sum, mul_smul]

theorem lift_apply (r) : m.lift r = ∑ k, op (r k) • m.basis k := rfl
@[simp] theorem j_lift (r k) : m.j (m.lift r) k = m.ρ 1 * r k := by classical simp [lift_apply, j_basis]
theorem sub_mem {f g} (h : ∀ k, m.j f k = m.j g k) : f - g ∈ I := by rw [← m.ker, map_sub, funext h, sub_self]

variable [θ.Unital]

@[simp] theorem unit (f k) : m.ρ 1 * m.j f k = m.j f k := by simp [← m.act one_apart]
theorem lift_j (f) : m.lift (m.j f) - f ∈ I := m.sub_mem (by simp)

end Model

namespace Lat

theorem saturated : Lat θ I → Saturated I
  | ⟨⟨m⟩⟩ => by convert saturated_bot_pi.comap m.j; ext; simp [m.ker]

theorem of_le [θ.Unital] (h : Lat θ I) (l : I ≤ J) (s : Saturated J) (z : γ) (t : ∀ a, a ⫫ z → ∀ f ∈ J, θ a * f ∈ J) : Lat θ J := by
  classical
  obtain ⟨⟨m⟩⟩ := h
  obtain ⟨p, i, e⟩ := Mx.saturated_iff_img.1 (s.comap m.lift)
  have e (r) : m.lift r ∈ J ↔ p *ᵥ r = r := by
    rw [← Submodule.mem_comap, e, Mx.mem_img]; exact ⟨by rintro ⟨x, rfl⟩; simp [i], fun h => ⟨r, h⟩⟩
  let δ : 𝒪 E →ᵣ Matrix m.κ m.κ (𝒪 E) := ⟨scalar _, fun g a => by ext : 1; simp [diagonal_apply]⟩
  have d (c r) : δ c *ᵥ r = fun k => c * r k := funext fun _ => mulVec_diagonal ..
  have P : (δ.toAct.comp m.ρ).Preserves (img p) := Act.preserves_of_apart (z, m.frame) fun a k => by
    refine RIdeal.mem_stab_img.2 ⟨δ (m.ρ a) * p, .symm (ext_of_mulVec_single fun n => ?_)⟩
    simp only [← mulVec_mulVec, Act.comp_apply, NHom.coe_toAct, ← e, d]
    refine (J.sub_mem_iff_left (t a (apart_prod.1 k).1 _ ((e (p *ᵥ Pi.single n 1)).2 (by rw [mulVec_mulVec, i])))).1 (l (m.sub_mem fun _ => ?_))
    simp [m.act (apart_prod.1 k).2, ← mul_assoc]
  obtain ⟨τ, -, c⟩ := P.exists_quotient (z := ()) i apart_unit apart_unit
  refine .of_matrix τ (Mx.lin (1 - p) ∘ₗ m.j) (fun f => ?_) (fun r => ⟨m.lift ((1 - p) *ᵥ r), ?_⟩) (τ, m.ρ, p, m.frame) fun a k f => ?_
  · rw [← J.add_mem_iff_right (l (m.lift_j f)), sub_add_cancel, e]; simpa [sub_mulVec, sub_eq_zero] using eq_comm
  · simp only [c.one, ← mulVec_mulVec, LinearMap.comp_apply, Mx.lin_apply, Act.comp_apply, NHom.coe_toAct, d, ← m.j_lift]
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := by simpa only [apart_prod] using k
    have k : a ⫫ δ.toAct.comp m.ρ := by apart
    have : τ a * (1 - p) = (1 - p) * δ (m.ρ a) := by
      have := P.mul_idem i k k₃
      rw [c k₁ k (sub_apart one_apart k₃.symm).symm, mul_assoc _ _ (1 - p)]; simp_all [mul_sub, sub_mul]
    simp only [LinearMap.comp_apply, Mx.lin_apply]
    rw [mulVec_mulVec, this, ← mulVec_mulVec, d, funext (m.act k₄ f)]

end Lat
end QuaternionForms.Refine
