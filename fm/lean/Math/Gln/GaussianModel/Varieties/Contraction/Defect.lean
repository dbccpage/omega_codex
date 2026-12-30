import Gln.GaussianModel.Varieties.Jets.SplitComplex
import Gln.GaussianModel.Varieties.Fibre.Cubic.Defect

noncomputable section
namespace GaussianVarieties.Contract
open RamanujanBound Function Finset Module
open Jets (rlen kos kos_apply kos_kos kos_add kos_comp gap hom Axial loss)
open Fintype (card)
open RamanujanBound.Koszul (sign)
export Fibre (FinLen realLength_nonneg realLength_mono relLength_eq rlen_eq_rlen_inf_ker_add_rlen_map realLength_map realLength_pi)
set_option linter.unusedSectionVars false

variable {Λ M M' Γ σ τ ι : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']

section
variable (A B C : Submodule Λ M) [FinLen Λ A] (f : M →ₗ[Λ] M')

theorem finLen_of_le {A B : Submodule Λ M} [FinLen Λ B] (h : A ≤ B) : FinLen Λ A := .of_le (moduleLength_mono h)

def exc : ℝ := rlen Λ (A.map B.mkQ)

theorem exc_eq_rlen_sub_rlen_inf : exc A B = rlen Λ A - rlen Λ ↥(A ⊓ B) := by rw [rlen_eq_rlen_inf_ker_add_rlen_map A B.mkQ, Submodule.ker_mkQ, exc]; ring
omit [FinLen Λ A] in
theorem lengthExcess_nonneg : 0 ≤ exc A B := realLength_nonneg
theorem gap_ne_top : gap A B ≠ ⊤ := (inferInstance : FinLen Λ (A.map B.mkQ)).1

variable {A B C} in
theorem lengthExcess_mono {A'} (a : A' ≤ A) (b : B ≤ C) : exc A' C ≤ exc A B := ENNReal.toReal_mono (gap_ne_top _ _) (Jets.gap_le a b)

theorem lengthExcess_triangle [FinLen Λ B] : exc A C ≤ exc A B + exc B C :=
  ENNReal.toReal_le_add ((Jets.gap_trans B).trans (add_le_add le_rfl (Jets.gap_le inf_le_right le_rfl))) (gap_ne_top _ _) (gap_ne_top _ _)

omit [FinLen Λ A] in
theorem lengthExcess_comap (B) : exc A (.comap f B) = exc (A.map f) B := congrArg _ (Jets.gap_comap ..)

theorem exc_map_le₂ : exc (A.map f) (B.map f) ≤ exc A B := lengthExcess_comap A f _ ▸ lengthExcess_mono le_rfl (Submodule.le_comap_map ..)

theorem exc_inf_inf_le₂ : exc (A ⊓ C) (B ⊓ C) ≤ exc A B := by
  rw [exc_eq_rlen_sub_rlen_inf, relLength_eq (show A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B by ac_rfl), ← exc_eq_rlen_sub_rlen_inf]; exact lengthExcess_mono inf_le_left le_rfl

theorem rlen_le_add_excess [FinLen Λ B] : rlen Λ A ≤ rlen Λ B + exc A B := by linarith [exc_eq_rlen_sub_rlen_inf A B, realLength_mono (inf_le_right : A ⊓ B ≤ _)]

variable {A B} in
theorem lengthExcess_of_le (h : B ≤ A) : exc A B = rlen Λ A - rlen Λ B := by rw [exc_eq_rlen_sub_rlen_inf, inf_eq_right.2 h]

variable {A B} in
omit [FinLen Λ A] in
theorem exc_eq_zero_of_le₂ (h : A ≤ B) : exc A B = 0 := congrArg ENNReal.toReal (Jets.gap_eq_zero h)

end

variable [SeminormedAddCommGroup Γ] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ] (N N' : Γ → Submodule Λ M) (x : σ → End Λ M) (d : σ → Γ)

def Shifts (N' : Γ → Submodule Λ M') (d : Γ) (f : M →ₗ[Λ] M') : Prop := ∀ ⦃g g' m⦄, m ∈ N g → g + d = g' → f m ∈ N' g'

structure Axes : Prop where
  mem (j) : Shifts N N (d j) (x j)
  comm (i j) : Commute (x i) (x j)

abbrev chains (g : Γ) : Submodule Λ (Finset σ → M) := .pi .univ fun T => N (g + ∑ j ∈ T, d j)

def koszulHomologyLength₄ (g : Γ) : ℝ := rlen Λ (chains N d g) - 2 * rlen Λ ((chains N d g).map (kos x))

def Reg (d g : Γ) (r ε : ℝ) : Prop := ∀ h, ‖h‖ ≤ r → koszulHomologyLength₄ N x (fun _ => d) (g + h) ≤ ε

variable {N N' x d} {g e e' : Γ} {f f' : End Λ M} {r r' ε ε' : ℝ}

omit [BigLength Λ] in
theorem Shifts.zero (h : Shifts N N' 0 f) (g) {m} (k : m ∈ N g) : f m ∈ N' g := h k (add_zero g)

theorem Shifts.mul {N''} (h : Shifts N' N'' e f) (k : Shifts N N' e' f') : Shifts N N'' (e + e') (f * f') := fun _ _ _ m q => h (k m rfl) (by rw [← q]; abel)

theorem Shifts.pow (h : Shifts N N e f) : ∀ n : ℕ, Shifts N N (n • e) (f ^ n)
  | 0 => by simp +contextual [Shifts]; grind
  | n + 1 => by simpa [succ_nsmul, pow_succ] using (h.pow n).mul h

theorem Reg.move (h : Reg N x e g r ε) (k : Γ) (l : ‖k‖ + r' ≤ r) : Reg N x e (g + k) r' ε := fun q b => add_assoc g k q ▸ h _ (by grw [norm_add_le, b, l])
theorem Reg.mono (h : Reg N x e g r ε) (l : r' ≤ r) (k : ε ≤ ε') : Reg N x e g r' ε' := fun q b => (h q (b.trans l)).trans k

theorem Axes.kos_mem (a : Axes N x d) {c} (h : c ∈ chains N d g) : kos x c ∈ chains N d g := fun T _ => by
  rw [kos_apply]; exact sum_mem fun j m => zsmul_mem (a.mem j (h _ trivial) (by rw [add_assoc, sum_erase_add _ _ m])) _

theorem Axes.pi {N : ι → Γ → Submodule Λ M} (a : ∀ i, Axes (N i) x d) : Axes (fun g => .pi .univ (N · g)) (fun j => (x j).compLeft ι) d :=
  ⟨fun j _ _ _ m q i _ => (a i).mem j (m i trivial) q, fun i j => LinearMap.ext fun _ => funext fun k => LinearMap.congr_fun ((a k).comm i j) _⟩

theorem Axes.twist (a : Axes N x d) (e) : Axes (fun g => N (g + e)) x d := ⟨fun j _ _ _ m q => a.mem j m (by rw [← q]; abel), a.comm⟩

theorem Axes.chains (a : Axes N x d) (e : τ → Γ) : Axes (chains N e) (fun j => (x j).compLeft _) d := .pi fun _ => a.twist _

theorem dfc_comp_add (e g) : koszulHomologyLength₄ (fun g => N (g + e)) x d g = koszulHomologyLength₄ N x d (g + e) := by
  rw [koszulHomologyLength₄, show chains (fun g => N (g + e)) d g = chains N d (g + e) by simp only [chains, add_right_comm], koszulHomologyLength₄]

theorem norm_sum_le_card {d : σ → Γ} (h : ∀ j, ‖d j‖ ≤ 1) (T : Finset σ) : ‖∑ j ∈ T, d j‖ ≤ card σ :=
  (norm_sum_le_of_le _ fun j _ => h j).trans (by simpa using T.card_le_univ)

variable [∀ g, FinLen Λ (N g)]

theorem defect_eq₂ : koszulHomologyLength₄ N x d g = 2 * rlen Λ ↥(chains N d g ⊓ (kos x).ker) - ∑ T : Finset σ, rlen Λ (N (g + ∑ j ∈ T, d j)) := by
  rw [← realLength_pi, koszulHomologyLength₄, rlen_eq_rlen_inf_ker_add_rlen_map (chains N d g) (kos x)]; ring

theorem Axes.defect_eq₂ (a : Axes N x d) : koszulHomologyLength₄ N x d g = exc (Contract.chains N d g ⊓ (kos x).ker) ((Contract.chains N d g).map (kos x)) := by
  rw [lengthExcess_of_le (by exact Submodule.map_le_iff_le_comap.2 fun c m => ⟨a.kos_mem m, kos_kos a.comm c⟩), koszulHomologyLength₄, rlen_eq_rlen_inf_ker_add_rlen_map _ (kos x)]; ring

theorem Axes.nonneg (a : Axes N x d) : 0 ≤ koszulHomologyLength₄ N x d g := a.defect_eq₂ ▸ lengthExcess_nonneg ..

theorem dfc_pi_le_sum [Fintype ι] (N : ι → Γ → Submodule Λ M) [∀ i g, FinLen Λ (N i g)] :
    koszulHomologyLength₄ (fun g => .pi .univ (N · g)) (fun j => (x j).compLeft ι) d g ≤ ∑ i, koszulHomologyLength₄ (N i) x d g := by
  simp only [defect_eq₂, realLength_pi, sum_sub_distrib, ← mul_sum]
  rw [sum_comm, ← realLength_pi, ← realLength_map (LinearMap.pi fun i => (LinearMap.proj (φ := fun _ : ι => M) i).compLeft _) fun _ _ h => funext₂ fun T i => congrFun₂ h i T]
  gcongr 2 * ?_ - _
  refine realLength_mono ?_
  rintro _ ⟨c, ⟨m, z : _ = _⟩, rfl⟩ i _
  exact ⟨fun T _ => m T trivial i trivial, funext fun T => by simpa [kos_apply] using congrFun₂ z T i⟩

theorem Reg.chains (h : Reg N x e g r ε) {d : τ → Γ} (b : ∀ j, ‖d j‖ ≤ 1) (l : r' + card τ ≤ r) :
    Reg (chains N d) (fun j => (x j).compLeft _) e g r' (2 ^ card τ * ε) := fun q k =>
  (dfc_pi_le_sum fun (T : Finset τ) g => N (g + ∑ j ∈ T, d j)).trans <| (sum_le_card_nsmul _ _ ε fun T _ => by
    rw [dfc_comp_add, add_assoc]; exact h _ (by grw [norm_add_le, k, norm_sum_le_card b, l])).trans (by simp)

theorem Shifts.mem_iSup {N : Γ → Submodule Λ M} {N' : Γ → Submodule Λ M'} {f} (h : Shifts N N' e f) : ∀ m ∈ iSup N, f m ∈ iSup N' :=
  iSup_le (a := (iSup N').comap f) fun _ _ m => Submodule.mem_iSup_of_mem _ (h m rfl)

def Axes.axial (a : Axes N x fun _ => e) (g : Γ) : Axial σ Λ ↥(iSup N) where
  deg n := (N (g + n • e)).comap (iSup N).subtype
  axis j := (x j).restrict (a.mem j).mem_iSup
  axis_mem j _ _ m := a.mem j m (by module)
  comm i j := LinearMap.ext fun _ => Subtype.ext (LinearMap.congr_fun (a.comm i j) _)

theorem rlen_map_eq_of_comp_eq {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] {i : V →ₗ[Λ] M} {j : V' →ₗ[Λ] M'} (inj : Injective j)
    {f : M →ₗ[Λ] M'} {u : V →ₗ[Λ] V'} (h : j ∘ₗ u = f ∘ₗ i) {A : Submodule Λ V} {B} (k : A.map i = B) : rlen Λ (A.map u) = rlen Λ (B.map f) := by
  rw [← realLength_map j inj, ← Submodule.map_comp, h, Submodule.map_comp, k]

theorem Axes.map_deg (a : Axes N x fun _ => e) (n) : ((a.axial g).deg n).map (iSup N).subtype = N (g + n • e) :=
  (Submodule.map_comap_subtype ..).trans (inf_eq_right.2 (le_iSup ..))

theorem Axes.finite (a : Axes N x fun _ => e) : (a.axial g).Finite := fun n => by
  rw [← Jets.moduleLength_map₂ _ (iSup N).injective_subtype, a.map_deg]; exact (inferInstance : FinLen Λ (N _)).1

theorem Axes.defect_axial (a : Axes N x fun _ => e) (n) : (a.axial g).defect n = koszulHomologyLength₄ N x (fun _ => e) (g + n • e) := by
  have q (T : Finset σ) : g + (n + #T) • e = g + n • e + ∑ _ ∈ T, e := by simp [add_smul, add_assoc]
  have k : ((a.axial g).chains n).map ((iSup N).subtype.compLeft _) = Contract.chains N (fun _ : σ => e) (g + n • e) := by
    simp only [Contract.chains, ← q]
    exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => id) fun c m => ⟨fun T => ⟨c T, Submodule.mem_iSup_of_mem _ (m T trivial)⟩, m, rfl⟩
  have i : Injective ((iSup N).subtype.compLeft (Finset σ)) := Subtype.val_injective.comp_left
  rw [Axial.defect, rlen_map_eq_of_comp_eq i (f := kos x) (LinearMap.ext (kos_comp (x := (a.axial g).axis) (y := x) (f := (iSup N).subtype) fun _ _ => rfl)) k, ← realLength_map _ i, k, koszulHomologyLength₄]

theorem exact_le {N₂ : Γ → Submodule Λ M} {N₀ : Γ → Submodule Λ M'} [∀ g, FinLen Λ (N₂ g)] [∀ g, FinLen Λ (N₀ g)] {x₀ f'}
    (a₂ : Axes N₂ x fun _ => e) (a : Axes N x fun _ => e) (a₀ : Axes N₀ x₀ fun _ => e)
    (s : Shifts N₂ N 0 f) (s' : Shifts N N₀ 0 f') (comm : ∀ j, Commute f (x j) ∧ f' ∘ₗ x j = x₀ j ∘ₗ f') (z : ∀ m, f' (f m) = 0) {c : ℕ} (b : ‖e‖ ≤ 1)
    (split : ∀ j, ∃ h h', Shifts N₀ N (c • e) h ∧ Shifts N N₂ (c • e) h' ∧ (∀ j, h ∘ₗ x₀ j = x j ∘ₗ h ∧ Commute h' (x j)) ∧
      ∀ g, ∀ m ∈ N g, h (f' m) + f (h' m) = (x j ^ c) m) (r₂ : Reg N₂ x e g (card σ * c) ε) (r : Reg N x e g (card σ * c) ε) :
    exc (N g ⊓ f'.ker) ((N₂ g).map f) ≤ loss σ c * ε := by
  have H {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] {N : Γ → Submodule Λ M} {N' : Γ → Submodule Λ M'} {x y}
      (a : Axes N x fun _ : σ => e) (a' : Axes N' y fun _ => e) {n : ℤ} {d f} (s : Shifts N N' d f) (q : d = n • e) (k : ∀ j, f ∘ₗ x j = y j ∘ₗ f) :
      (a.axial g).Hom (a'.axial g) n (f.restrict s.mem_iSup) := ⟨fun m => s m (by rw [q]; module), fun j _ => Subtype.ext (LinearMap.congr_fun (k j) _)⟩
  have := Axial.exact_le (c := c) (ε := ε) a₂.finite a.finite a₀.finite (H a₂ a s (by simp) (comm · |>.1)) (H a a₀ s' (by simp) (comm · |>.2)) (fun _ => Subtype.ext (z _))
    (fun j => have ⟨h, h', u, v, k, q⟩ := split j
      ⟨_, _, H a₀ a u (by simp) (k · |>.1), H a a₂ v (by simp) (k · |>.2), fun m => Subtype.ext <|
        (iSup_le (a := (h ∘ₗ f' + f ∘ₗ h').eqLocus (x j ^ c)) q m.2).trans (by rw [Axes.axial, End.pow_restrict]; rfl)⟩)
    fun q l => by
      have : ‖q • e‖ ≤ card σ * c := by grw [norm_zsmul_le, b, mul_one, Int.norm_eq_abs]; exact mod_cast l
      simpa only [Axes.defect_axial] using ⟨r₂ _ this, r _ this⟩
  rw [rlen_map_eq_of_comp_eq (iSup N₀).injective_subtype (f := f') rfl (a.map_deg 0), rlen_map_eq_of_comp_eq (iSup N).injective_subtype (f := f) rfl (a₂.map_deg 0),
    ← realLength_map _ (iSup N).injective_subtype, a.map_deg, zero_smul, add_zero, rlen_eq_rlen_inf_ker_add_rlen_map (N g) f'] at this
  rw [lengthExcess_of_le (by exact Submodule.map_le_iff_le_comap.2 fun m k => ⟨s k (add_zero _), z m⟩)]; linarith

def contract (t : σ) : End Λ (Finset σ → M) := .pi fun T => if t ∈ T then 0 else sign t T • .proj (insert t T)

theorem contract_apply (t : σ) (c) : (contract t : End Λ (Finset σ → M)) c = Koszul.contract t c := funext fun T => by simp [contract, Koszul.contract, DFunLike.ite_apply]

theorem shifts_contract (t : σ) : Shifts (chains N d) (chains N d) (d t) (contract t) := fun g _ c m q T _ => by
  by_cases n : t ∈ T <;> simp [contract, n]
  exact zsmul_mem (by simpa [← q, sum_insert n, add_assoc] using m (insert t T)) _

theorem commute_contract (t : σ) (f : End Λ M) : Commute (contract t) (f.compLeft _) := LinearMap.ext fun c => funext fun T => by by_cases n : t ∈ T <;> simp [contract, n]
theorem commute_kos (h : ∀ j, Commute f (x j)) : Commute (kos x) (f.compLeft _) := LinearMap.ext fun c => (kos_comp (fun i => LinearMap.congr_fun (h i)) c).symm
theorem commute_pi (h : Commute f f') : Commute (f.compLeft ι) (f'.compLeft ι) := LinearMap.ext fun _ => funext fun _ => LinearMap.congr_fun h _
theorem Shifts.chains {N : Γ → Submodule Λ M} (h : Shifts N N' e f) : Shifts (chains N d) (chains N' d) e (f.compLeft _) :=
  fun _ _ _ m q T _ => h (m T trivial) (by rw [← q]; abel)
theorem Axes.shifts (a : Axes N x d) : Shifts (Contract.chains N d) (Contract.chains N d) 0 (kos x) := fun _ _ _ m q => by simpa [← q] using a.kos_mem m

theorem kos_contract (x : σ → End Λ M) (t c) : Koszul.contract t (kos x c) + kos x (Koszul.contract t c) = fun T => x t (c T) := funext fun T => by
  have k c T : kos x c T = ∑ j, x j (Koszul.d (Pi.single j (1 : ℤ)) c T) := by simp [kos_apply, Koszul.d_apply, Pi.single_apply, apply_ite (x _)]
  have := Fintype.sum_congr _ _ fun j => congrArg (x j) (Koszul.d_contract (Pi.single j (1 : ℤ)) t c T)
  simp only [map_add, sum_add_distrib, ← k] at this
  rw [add_comm]
  convert this using 1
  · by_cases n : t ∈ T <;> simp [Koszul.contract, n, k, smul_sum]
  · simp [Pi.single_apply, apply_ite (x _)]

theorem defect_le_of_dvd {z : τ → End Λ M} {d : τ → Γ} (a : Axes N x fun _ => e) (a' : Axes N z d) (b : ‖e‖ ≤ 1) (b' : ∀ j, ‖d j‖ ≤ 1) (comm : ∀ i j, Commute (x i) (z j))
    (dvd : ∀ j, ∃ t y, Shifts N N (e - d t) y ∧ x j = y * z t ∧ (∀ i, Commute y (x i)) ∧ ∀ i, Commute y (z i)) (r : Reg N x e g (card σ + card τ) ε) :
    koszulHomologyLength₄ N z d g ≤ loss σ 1 * (2 ^ card τ * ε) := by
  have r := r.chains b' (r' := card σ * (1 : ℕ)) (by simp)
  have k j := commute_kos (comm j)
  rw [a'.defect_eq₂]
  refine exact_le (c := 1) (a.chains d) (a.chains d) (a.chains d) a'.shifts a'.shifts (fun j => ⟨k j, k j⟩) (kos_kos a'.comm) b (fun j => ?_) r r
  obtain ⟨t, y, sy, q, cx, cz⟩ := dvd j
  have sh : Shifts (chains N d) (chains N d) (1 • e) (y.compLeft _ * contract t) := by simpa using sy.chains.mul (shifts_contract (d := d) t)
  have ch i := (commute_pi (cx i)).mul_left (commute_contract t (x i))
  refine ⟨_, _, sh, sh, fun i => ⟨ch i, ch i⟩, fun _ c _ => ?_⟩
  rw [End.mul_apply, End.mul_apply, ← kos_comp (x := z) (y := z) (f := y) fun i => LinearMap.congr_fun (cz i), ← map_add, contract_apply, contract_apply, kos_contract, q, pow_one]; rfl

end GaussianVarieties.Contract
