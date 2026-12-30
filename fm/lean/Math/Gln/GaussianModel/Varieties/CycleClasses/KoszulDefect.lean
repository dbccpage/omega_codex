import Gln.GaussianModel.Varieties.CycleClasses.GradedDimension
import Gln.GaussianModel.Varieties.Jets.SplitComplex
import Gln.GaussianModel.Varieties.Germ.Solutions

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Jets Finset
open RamanujanBound.Koszul (sign)

variable {k R ι σ τ : Type} [Field k] [Ring R] [Algebra k R] {X Y : Variety k} {A B C : X.Rep R} (M : X.Rep R) {g h : X.G}
  [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ] (z : σ → X.Form)

def level (g : X.G) : Submodule R M := { (M.deg g).toAddSubmonoid with smul_mem' := fun r _ => M.act_mem r }

@[simp] theorem mem_level {m : M} : m ∈ level M g ↔ m ∈ M.deg g := .rfl

def levelPart (g : X.G) : level M g ≃ₗ[R] M.Part g where
  toFun m := ⟨m.1, m.2⟩
  invFun m := ⟨m.1, m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Spaced M] : Module.Finite R (level M g) := .equiv (levelPart M g).symm

def op (a : X.A) : Module.End R M := ⟨⟨(a • ·), smul_add a⟩, fun r m => (smul_comm r a m).symm⟩

@[simp] theorem op_apply (a : X.A) (m : M) : op M a m = a • m := rfl

theorem op_comm (a b : X.A) : Commute (op M a) (op M b) := LinearMap.ext (smul_comm a b)

def chains (g : X.G) : Submodule R (Finset σ → M) := .pi .univ fun T => level M (g + ∑ j ∈ T, (z j).deg)

abbrev diff := kos fun j => op M (z j).val

theorem diff_diff (c) : diff M z (diff M z c) = 0 := kos_kos (fun _ _ => op_comm ..) c

theorem diff_mem (c) (m : c ∈ chains M z g) : diff M z c ∈ chains M z g := fun T _ => by
  rw [kos_apply]
  exact Submodule.sum_mem _ fun j h => zsmul_mem (M.smul_mem' (z j).mem (m _ trivial) (by rw [← sum_erase_add _ _ h]; abel)) _

def axial (x : X.System σ) (g : X.G) : Axial σ R M :=
  ⟨fun j => level M (g + j • x.deg), fun j => op M (x.val j), fun j _ _ h => M.smul_mem' (x.mem j) h (by module), fun _ _ => op_comm ..⟩

variable [Norm R] [Neumann R]

def defect (g : X.G) : ℝ := (hom (diff M z) (chains M z g)).toReal

theorem defect_nonneg (g) : 0 ≤ defect M z g := ENNReal.toReal_nonneg

theorem map_level (f : A ⟶ B) (g) : (level A g).map f.lin = level B g ⊓ f.lin.range :=
  le_antisymm (fun _ ⟨m, h, e⟩ => e ▸ ⟨f.mod.map_mem h, m, rfl⟩) fun n h =>
    have ⟨m, e⟩ := (Rep.mem_range_part (u := f) (n := ⟨n, h.1⟩)).2 h.2
    ⟨m.1, m.2, congrArg Rep.Part.val e⟩

theorem rdim_map_level_eq_lrank (f : A ⟶ B) (g) : rdim R ((level A g).map f.lin) = linearMapRealRank (f.part g) := by
  rw [linearMapRealRank, realModuleDim_congr (Submodule.equivMapOfInjective ((level B g).subtype ∘ₗ (levelPart B g).symm.1) (Rep.Part.val_injective (E := B)) (f.part g).range)]
  exact realModuleDim_congr (.ofEq _ _ (le_antisymm (fun _ ⟨m, h, e⟩ => ⟨_, ⟨⟨m, h⟩, rfl⟩, e⟩) fun _ ⟨_, ⟨m, rfl⟩, e⟩ => ⟨m.1, m.2, e⟩))

theorem map_chains (f : A ⟶ B) (g c) : c ∈ (chains A z g).map (f.lin.compLeft _) ↔ c ∈ chains B z g ∧ ∀ T, c T ∈ Set.range f.hom := by
  refine ⟨fun ⟨b, h, e⟩ => e ▸ ⟨fun T m => f.mod.map_mem (h T m), fun T => ⟨_, rfl⟩⟩, fun h => ?_⟩
  choose b m e using fun T => (map_level f _).ge ⟨h.1 T trivial, h.2 T⟩
  exact ⟨b, fun T _ => m T, funext e⟩

variable [Spaced M]

theorem finite_chains (g) : moduleLength R (chains M z g) ≠ ⊤ := (finDim_piSub _).ne_top

theorem defect_eq (g) : hom (diff M z) (chains M z g) ≠ ⊤ ∧ defect M z g = rdim R (chains M z g) - 2 * rdim R ((chains M z g).map (diff M z)) :=
  (gap_eq (diff M z) (finite_chains M z g) (B := (chains M z g).map (diff M z)) fun _ ⟨c, m, e⟩ => e ▸ ⟨diff_mem M z c m, diff_diff ..⟩).imp_right fun e =>
    e.trans (by rw [sub_sub, ← two_mul]; rfl)

theorem ofReal_defect (g) : hom (diff M z) (chains M z g) = .ofReal (defect M z g) := (ENNReal.ofReal_toReal (defect_eq M z g).1).symm

theorem finite_axial (x : X.System σ) (g) : (axial M x g).Finite := fun _ => FinDim.ne_top (M := level M _)

theorem defect_axial (x : X.System σ) (g) (j : ℤ) : (axial M x g).defect j = defect M x.form (g + j • x.deg) := by
  have : (axial M x g).chains j = chains M x.form (g + j • x.deg) := by simp [Axial.chains, chains, axial, add_smul, add_assoc, System.form]
  rw [(defect_eq ..).2, ← this]; rfl

theorem defect_le (g) : defect M z g ≤ ∑ T : Finset σ, dim M (g + ∑ j ∈ T, (z j).deg) := by
  rw [(defect_eq ..).2]
  refine (sub_le_self _ (mul_nonneg zero_le_two ENNReal.toReal_nonneg)).trans_eq ?_
  exact (rdim_pi_univ_eq_sum _).trans (sum_congr rfl fun _ _ => realModuleDim_congr (levelPart ..))

private theorem le_of_ofReal {a b c : ℝ} (h : ENNReal.ofReal a ≤ .ofReal b + .ofReal c) (p : 0 ≤ b := by exact defect_nonneg ..) (q : 0 ≤ c := by exact defect_nonneg ..) :
    a ≤ b + c := by rwa [← ENNReal.ofReal_add p q, ENNReal.ofReal_le_ofReal_iff (add_nonneg p q)] at h

theorem Seq.defect (s : Seq A B C) [Spaced A] [Spaced B] [Spaced C] (g) :
    defect A z g ≤ defect B z g + defect C z g ∧ defect B z g ≤ defect C z g + defect A z g ∧ defect C z g ≤ defect A z g + defect B z g := by
  obtain ⟨u, v, i, e, s⟩ := s
  have k {A B : X.Rep R} (f : A ⟶ B) := hom_le (A := chains A z g) (diff_diff A z)
    (kos_comp (f := f.lin) (y := fun j => op B (z j).val) fun j => f.hom.map_smul _) (diff_mem A z)
  have a : chains A z g ⊓ (u.lin.compLeft _).ker = ⊥ := by rw [LinearMap.ker_eq_bot.2 i.comp_left, inf_bot_eq]
  have b : (chains A z g).map (u.lin.compLeft _) = chains B z g ⊓ (v.lin.compLeft _).ker :=
    Submodule.ext fun c => (map_chains ..).trans (and_congr_right' ((forall_congr' fun T => (e _).symm).trans funext_iff.symm))
  have c : (chains B z g).map (v.lin.compLeft _) = chains C z g := Submodule.ext fun c => (map_chains ..).trans (and_iff_left fun _ => s _)
  have p := k u
  have q := k v
  rw [a, b, show hom (diff A z) ⊥ = 0 from gap_eq_zero (by simp), add_zero, zero_add] at p
  rw [c, ← p.1.antisymm p.2.2] at q
  simp only [ofReal_defect] at q
  exact ⟨le_of_ofReal q.2.1, le_of_ofReal q.1, le_of_ofReal q.2.2⟩

omit [Spaced M] in
@[simp] theorem defect_twist (h g) : defect (M.twist h) z g = defect M z (g + h) :=
  congrArg (fun A => (hom (diff M z) (.pi .univ A)).toReal) (funext fun _ => congrArg (level M) (add_right_comm ..))

theorem defect_pow [Fintype ι] (x : X.System σ) (g) : defect (Rep.pi fun _ : ι => M) x.form g ≤ Fintype.card ι * defect M x.form g := by
  have : axial (Rep.pi fun _ : ι => M) x g = (axial M x g).pi ι 0 := by simp only [Axial.pi, axial, add_zero]; rfl
  simpa [defect_axial] using ((defect_axial (Rep.pi fun _ : ι => M) x g 0).symm.trans (congrArg (·.defect 0) this)).trans_le (Axial.defect_pi (finite_axial M x g))

theorem exact_le [Spaced A] [Spaced B] [Spaced C] (x : X.System σ) (u : A ⟶ B) (v : B ⟶ C) (z : ∀ m, v (u m) = 0) {c : ℕ} {ε : ℝ}
    (split : ∀ j, ∃ (h : C ⟶ B.twist (c • x.deg)) (h' : B ⟶ A.twist (c • x.deg)), ∀ m, (show B from h (v m)) + u (h' m) = x.val j ^ c • m)
    (small : ∀ q : ℤ, |q| ≤ Fintype.card σ * c → defect A x.form (g + q • x.deg) + defect B x.form (g + q • x.deg) ≤ ε) :
    dim B g ≤ linearMapRealRank (v.part g) + linearMapRealRank (u.part g) + loss σ c * ε := by
  have k {A B : X.Rep R} (f : A ⟶ B) : (axial A x g).Hom (axial B x g) 0 f.lin := ⟨fun h => by simpa [axial] using f.mod.map_mem h, fun _ => f.hom.map_smul _⟩
  have k' {A B : X.Rep R} (f : A ⟶ B.twist (c • x.deg)) : (axial A x g).Hom (axial B x g) c f.lin :=
    ⟨fun {j m} h => by simpa [axial, add_smul, add_assoc] using show f m ∈ B.deg (g + j • x.deg + c • x.deg) from f.mod.map_mem h, fun _ => f.hom.map_smul _⟩
  have p (a : X.A) (n : ℕ) (m) : (op B a ^ n) m = a ^ n • m := by induction n <;> simp [pow_succ', mul_smul, *]
  have := Axial.exact_le (finite_axial A x g) (finite_axial B x g) (finite_axial C x g) (k u) (k v) z (c := c) (ε := ε)
    (fun j => have ⟨h, h', e⟩ := split j; ⟨_, _, k' h, k' h', fun m => (e m).trans (p ..).symm⟩) fun q l => by
      simp only [defect_axial]
      constructor <;> linarith [small q l, defect_nonneg A x.form (g + q • x.deg), defect_nonneg B x.form (g + q • x.deg)]
  rw [show (axial B x g).deg 0 = level B g by simp [axial], show (axial A x g).deg 0 = level A g by simp [axial]] at this
  rwa [dim, ← realModuleDim_congr (levelPart B g), ← rdim_map_level_eq_lrank, ← rdim_map_level_eq_lrank]

theorem defect_mul (j) (a b c : X.Form) (val : c.val = a.val * b.val) (deg : c.deg = a.deg + b.deg) (g) :
    defect M (update z j c) g ≤ defect M (update z j b) (g + a.deg) + defect M (update z j a) g := by
  refine le_of_ofReal ?_
  simp only [← ofReal_defect]
  let ε := kos (Pi.single j (1 : Module.End R M))
  let y := update (fun i => op M (z i).val) j 0
  let κ := kos y
  let π : Module.End R (Finset σ → M) := .pi fun T => if j ∈ T then 0 else .proj T
  let x (a : X.Form) : Module.End R (Finset σ → M) := (op M a.val).compLeft _
  have hε (c T) : ε c T = if j ∈ T then sign j T • c (T.erase j) else 0 := by simp [ε, kos_apply, Pi.single_apply, DFunLike.ite_apply]
  have hπ (c T) : π c T = if j ∈ T then 0 else c T := by simp [π, DFunLike.ite_apply]
  have hx (a c T) : x a c T = a.val • c T := rfl
  have K (a c) : diff M (update z j a) c = κ c + x a (ε c) := by
    have : (fun i => op M (update z j a i).val) = y + Pi.single j (op M a.val) := by funext i; by_cases h : i = j <;> simp [h, y]
    rw [diff, this, kos_add]
    ext; simp [κ, hx, hε, kos_apply, Pi.single_apply, DFunLike.ite_apply, smul_comm a.val]
  have yx (a i) : Commute (op M a) (y i) := by by_cases h : i = j <;> simp [y, h, op_comm]
  have yy (i l) : Commute (y i) (y l) := by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, op_comm]
  have εε (c) : ε (ε c) = 0 := by ext; simp [hε]
  have εκ (c) : ε (κ c) = -κ (ε c) := by
    have := kos_kos (x := y + Pi.single j 1) (fun i l => by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, op_comm]) c
    simp only [kos_add, map_add, kos_kos yy] at this
    rw [εε] at this
    exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have κx (a c) : κ (x a c) = x a (κ c) := (kos_comp (fun i => LinearMap.congr_fun (yx a.val i)) c).symm
  have εx (a c) : ε (x a c) = x a (ε c) := by ext T; by_cases h : j ∈ T <;> simp [hε, hx, h, smul_comm a.val]
  have πx (a c) : π (x a c) = x a (π c) := by ext T; by_cases h : j ∈ T <;> simp [hπ, hx, h]
  have ππ (c) : π (π c) = π c := by ext T; by_cases h : j ∈ T <;> simp [hπ, h]
  have πε (c) : π (ε c) = 0 := by ext T; by_cases h : j ∈ T <;> simp [hπ, hε, h]
  have επ (c) : ε (π c) = ε c := by ext T; simp [hπ, hε]
  have κπ (c) : κ (π c) = π (κ c) := by
    ext T
    simp only [κ, hπ, kos_apply]
    split
    · exact sum_eq_zero fun i _ => by by_cases h : j = i <;> simp [y, *]
    · simp [*]
  have xx (m) : x c m = x a (x b m) ∧ x c m = x b (x a m) := ⟨by ext; simp [hx, val, mul_smul], by ext; simp [hx, val, mul_comm a.val, mul_smul]⟩
  have S (a) (T : Finset σ) : ∑ i ∈ T, (update z j a i).deg = (if j ∈ T then a.deg else 0) + ∑ i ∈ T.erase j, (z i).deg := by
    rw [← sum_congr rfl fun i (m : i ∈ T.erase j) => congrArg Form.deg (update_of_ne (ne_of_mem_erase m) a z)]
    split <;> simp [*]
  have mem (a g c) : c ∈ chains M (update z j a) g ↔ ∀ T, c T ∈ M.deg (g + (if j ∈ T then a.deg else 0) + ∑ i ∈ T.erase j, (z i).deg) := by
    simp only [chains, Submodule.mem_pi, S, add_assoc, Set.mem_univ, true_imp_iff, mem_level]
  clear_value ε κ π x
  let α := π + x b * (1 - π)
  let β := x a * π + (1 - π)
  refine (gap_trans (((chains M (update z j b) (g + a.deg)).map (diff M (update z j b))).comap β)).trans (add_le_add ?_ ?_)
  · rw [gap_comap]
    refine gap_le ?_ le_rfl
    rintro _ ⟨c, ⟨m, z : _ = _⟩, rfl⟩
    refine ⟨(mem ..).2 fun T => ?_, Eq.trans ?_ ((congrArg β z).trans (map_zero _))⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · simpa [β, hx, hπ, h, deg, add_assoc] using this
      · rw [show β c T = a.val • c T by simp [β, hx, hπ, h]]
        exact M.smul_mem' a.mem this (by simp only [h, ite_false]; abel)
    · simp [β, K, κx, εx, πx, πε, επ, κπ, (xx _).1]
      rw [← (xx _).1, ← (xx _).2]; abel
  · refine (gap_mono (A' := (chains M (update z j a) g ⊓ (diff M (update z j a)).ker).map α) ?_ le_rfl).trans ?_
    · rintro c ⟨⟨m, z : _ = _⟩, w, n, q⟩
      replace m := (mem ..).1 m
      replace n := (mem ..).1 n
      have z' : π (κ c) = 0 := by simpa [K, πx, πε] using congrArg π z
      have q₁ : π (κ w) = x a (π c) := by simpa [K, β, πx, πε, ππ] using congrArg π q
      have q₂ : -κ (ε w) = x a (ε c) := by simpa [επ, εκ, εx] using congrArg ε q₁
      refine Submodule.mem_sup.2 ⟨_, ⟨π c + ε w, ⟨(mem ..).2 fun T => ?_, ?_⟩, rfl⟩, _, ⟨w - π w, (mem ..).2 fun T => ?_, rfl⟩, ?_⟩
      · by_cases h : j ∈ T
        · simpa [hπ, hε, h] using zsmul_mem (n (T.erase j)) (sign j T)
        · simpa [hπ, hε, h] using m T
      · simp [K, κπ, z', επ, εε, ← q₂]
      · by_cases h : j ∈ T
        · simpa [hπ, h, deg, add_assoc] using n T
        · simp [hπ, h]
      · simp [K, β] at q
        simp [α, K, ππ, πε, κπ, επ, q₁]
        linear_combination (norm := abel) q
    rw [← gap_comap]
    refine gap_le le_rfl ?_
    rintro _ ⟨c, m, rfl⟩
    refine ⟨α c, (mem ..).2 fun T => ?_, ?_⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · rw [show α c T = b.val • c T by simp [α, hx, hπ, h]]
        exact M.smul_mem' b.mem this (by simp only [h, ite_true, deg]; abel)
      · simpa [α, hx, hπ, h] using this
    · simp [α, K, κx, εx, πx, πε, επ, κπ, (xx _).2]
      abel

end GaussianVarieties.Class
