import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.ColumnInjectivity
import Gln.GaussianModel.SteinbergForms.Unitary.Building.Main

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Building Finset Function Module

variable [Datum] {ι : Type} [DecidableEq ι] (col : ι → Submodule ℝ (LeafGroup → ℝ)) (S T : Finset ι)

structure DependsOnlyOnFactors (φ : Building.Form ι) : Prop where
  form : Building.IsForm φ
  bounded : ∃ C, ∀ g, ‖φ 1 g‖ ≤ C
  mem : ∀ c ∈ S, ∀ g, (fun y => φ 1 (update g c y)) ∈ col c
  const : ∀ c ∉ S, ∀ g y, φ 1 (update g c y) = φ 1 g
  fixed (s : (ι × _) × _) : s.1.1 ∉ S → ∀ t h, φ (h * step s t) = φ h

def sliced : Submodule ℝ (Building.Form ι) where
  carrier := {φ | DependsOnlyOnFactors col S φ}
  zero_mem' := ⟨⟨fun _ _ _ => rfl, by simp, continuous_const⟩, ⟨0, by simp⟩, fun _ _ _ => zero_mem _, by simp, fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨a, ⟨_, b⟩, c, d, e⟩ ⟨p, ⟨_, q⟩, r, s, t⟩ => ⟨⟨fun _ k h => congr($(a.1 k h) + $(p.1 k h)), by simp [a.2, p.2], a.3.add p.3⟩,
    ⟨_, fun g => norm_add_le_of_le (b g) (q g)⟩, fun i k g => add_mem (c i k g) (r i k g), fun i k => by simp [d i k, s i k], fun i k => by simp [e i k, t i k]⟩
  smul_mem' r _ := fun ⟨a, ⟨_, b⟩, c, d, e⟩ => ⟨⟨fun _ k h => congr(r • $(a.1 k h)), by simp [a.2], a.3.const_smul r⟩,
    ⟨_, fun g => norm_mul_le_of_le (le_refl ‖r‖) (b g)⟩, fun i k g => Submodule.smul_mem _ r (c i k g), fun i k => by simp [d i k], fun i k => by simp [e i k]⟩

def core : Submodule ℝ (Building.Form ι) := sSup {N | N ≤ sliced col S ∧ ∀ s, N ≤ N.comap (mean s)}

variable {col S T} {φ : Building.Form ι}

theorem isSliced (h : φ ∈ core col S) : DependsOnlyOnFactors col S φ := sSup_le (a := sliced col S) (fun _ => And.left) h

theorem le_core {N} (a : N ≤ sliced col S) (b : ∀ s, N ≤ N.comap (mean s)) : N ≤ core col S := le_sSup ⟨a, b⟩

theorem isModule_core : IsModule (core col S) := ⟨fun _ h => (isSliced h).form.level, fun s =>
  sSup_le (a := (core col S).comap (mean s)) fun _ h => (h.2 s).trans (Submodule.comap_mono (le_core h.1 h.2))⟩

theorem core_mul (d : Disjoint S T) : core col S * core col T ≤ core col (S ∪ T) := by
  refine le_core (Submodule.mul_le.2 fun φ x ψ y => ?_) fun s => Submodule.mul_le.2 fun φ x ψ y => Submodule.mem_comap.2 ?_
  · obtain ⟨⟨a, ⟨_, b⟩, c, u, e⟩, p, ⟨_, q⟩, r, s, t⟩ := And.intro (isSliced x) (isSliced y)
    refine ⟨⟨fun _ k h => congr($(a.1 k h) * $(p.1 k h)), by simp [a.2, p.2], a.3.mul p.3⟩, ⟨_, fun g => norm_mul_le_of_le (b g) (q g)⟩, fun i k g => ?_,
      fun i k => by simp [u i (notMem_union.1 k).1, s i (notMem_union.1 k).2], fun i k => by simp [e i (notMem_union.1 k).1, t i (notMem_union.1 k).2]⟩
    obtain k | k := mem_union.1 k
    · simpa [s i (disjoint_left.1 d k), Pi.smul_def, mul_comm] using (col i).smul_mem (ψ 1 g) (c i k g)
    · simpa [u i (disjoint_right.1 d k), Pi.smul_def] using (col i).smul_mem (φ 1 g) (r i k g)
  by_cases k : s.1.1 ∈ S
  · convert Submodule.mul_mem_mul (isModule_core.stable s φ x) y using 1
    ext1 h; simp only [Pi.mul_apply, mean_apply, (isSliced y).fixed s (disjoint_left.1 d k), ← sum_mul, smul_mul_assoc]
  · convert Submodule.mul_mem_mul x (isModule_core.stable s ψ y) using 1
    ext1 h; simp only [Pi.mul_apply, mean_apply, (isSliced x).fixed s k, ← mul_sum, mul_smul_comm]

theorem pair_mem_core {f K} (h : IsPair true false f K) {u : Bool → ι} (inj : Injective u) (a : col (u true) = columns K) (b : col (u false) = columns (K ∘ Prod.swap)) (C) :
    (fun x g => h.form C (x ∘ Prod.map u id) (g ∘ u)) ∈ core col (univ.image u) := by
  let L : Building.Form Bool →ₗ[ℝ] Building.Form ι := ⟨⟨fun φ x g => φ (x ∘ Prod.map u id) (g ∘ u), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have off (φ) (s : (ι × _) × _) (k : s.1.1 ∉ univ.image u) (t x) : L φ (x * step s t) = L φ x := funext fun g => congrArg (φ · _) <| funext fun j => by
    have : Prod.map u id j ≠ s.1 := fun e => k (mem_image.2 ⟨j.1, mem_univ _, congrArg Prod.fst e⟩)
    simp [step, this]
  refine le_core (N := h.form.range.map L) ?_ ?_ ⟨_, ⟨C, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨C, rfl⟩, rfl⟩
    have p := h.isForm ⟨_, C, rfl⟩
    refine ⟨⟨fun y k x => funext fun g => congrFun (p.level (x := y ∘ Prod.map u id) (mem_faceStabiliser.2 fun _ _ _ => mem_faceStabiliser.1 k _ _ trivial) (x ∘ Prod.map u id)) _,
      fun δ x g => p.smul (δ ∘ u) (x ∘ Prod.map u id) (g ∘ u), p.continuous.comp (Pi.continuous_precomp u)⟩, (h.bounded ⟨_, C, rfl⟩).imp fun _ l g => l (g ∘ u),
      forall_mem_image.2 fun c _ g => ?_, fun c k g y => congrArg (h.form C 1) (update_comp_eq_of_forall_ne _ _ fun i e => k (mem_image.2 ⟨i, mem_univ _, e⟩)), off _⟩
    change (fun y => h.form C 1 (update g (u c) y ∘ u)) ∈ _
    simp only [update_comp_eq_of_injective _ inj]
    cases c
    swap; · exact a ▸ h.mem_columns C _
    rw [b]
    convert h.swap.mem_columns ⟨C, locals_swap _ _ C.2⟩ (g ∘ u) using 2
    exact tendsto_nhds_unique (by simpa only [h.poincare_swap C.2] using h.tendsto C _ _) (h.swap.tendsto ..)
  rintro ⟨⟨c, i⟩, k⟩ _ ⟨φ, p, rfl⟩
  by_cases o : c ∈ univ.image u
  · obtain ⟨c, -, rfl⟩ := mem_image.1 o
    refine ⟨_, h.isModule.stable ((c, i), k) φ p, funext₂ fun x g => ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, mean_apply, Pi.smul_apply, Finset.sum_apply]
    exact congrArg _ (sum_congr rfl fun t _ => congrArg (φ · _) (funext fun (d, j) => by simp [step, Pi.mulSingle_apply, inj.eq_iff]))
  · exact ⟨φ, p, funext fun x => by simp only [mean_apply, off φ ((c, i), k) o, sum_option_zmod_const]; exact (inv_smul_smul₀ (by positivity) _).symm⟩

structure IsFaithful (A : Coeffs ι) : Prop where
  injective : Injective A.val
  mean {s} {δ : _ → ι → Γ} (f g) : (∀ t, mats (δ t) * step s t ∈ faceStabiliser .univ) → A.val (A.e s.1 (s.2 + 1) f) g = (ℓ + 1 : ℝ)⁻¹ • ∑ t, A.val f (δ t • g)

variable [Fintype ι]

theorem eq_zero_of_points {F : (ι → LeafGroup) → ℝ} {s : ι → Finset LeafGroup} (sep : ∀ c g, (∀ y ∈ s c, F (update g c y) = 0) → ∀ y, F (update g c y) = 0)
    (z : ∀ g : Fintype.piFinset s, F g = 0) (g) : F g = 0 := by
  suffices ∀ (T : Finset ι) (g : ι → LeafGroup), (∀ c ∉ T, g c ∈ s c) → F g = 0 from this univ g (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun g p => z ⟨g, by simpa using p⟩
  | insert c T _ last =>
    intro g p
    simpa using sep c g (fun y q => last _ fun d z => by obtain rfl | e := eq_or_ne d c; exacts [by simpa, by simp [e, p, z]]) (g c)

@[reducible] def coeffs {N : Submodule ℝ (Building.Form ι)} (h : IsModule N) (p : ∀ φ : N, DependsOnlyOnFactors col univ φ.1) (hecke : ∀ j, IsHecke ℓ fun k => h.op (j, k - 1)) : Coeffs ι where
  N := N
  val := .proj 1 ∘ₗ Submodule.subtype _
  e j k := h.op (j, k - 1)
  hecke := hecke
  comm _ _ ne := h.op_comm fun _ _ => Pi.mulSingle_commute ne ..
  tame φ := ⟨(p φ).form.continuous.measurable, (p φ).bounded⟩
  invariant {_ S φ} _ e δ k g := ((p φ).form.smul_eq δ g).trans <| by
    simpa using congrFun (le_periods (S := S) (p φ).form.level (fun s z => by simpa using congrArg Subtype.val (e _ z)) (inv_mem (x := mats δ) k) 1) g
  mem_units {_ S u} sub aff e g := by
    let w (x) : affine (ι × Fin 2) (Fin n) := ⟨fun p => (u p).1 x g, aff ⟨⟨fun φ => φ.1 x g, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩
    refine (exists_unit sub (w := w) (fun y k x => Subtype.ext (funext fun _ => congrFun ((p _).form.level k x) g)) fun s z x => Subtype.ext (funext fun p => ?_)).imp
      fun _ => .imp_right fun k δ o => funext fun q => ((p _).form.smul_eq δ g).trans ?_
    · simpa [w, mean_apply, -Fintype.sum_option] using congr($(e _ z p).1 x g)
    · simpa using congr($(k _ (inv_mem (x := mats δ) o)).1 q)

theorem exists_coeffs {e} {f : ι → _} {K : ι → _} (h : ∀ c, Approx e (f c) (K c)) : ∃ A : Coeffs ι, IsFaithful A ∧ FiniteDimensional ℝ A.N ∧
    (∀ φ ∈ core (columns <| K ·) univ, ∃ x, A.val x = φ 1) ∧
      ∀ P : Submodule ℝ A.N, (∀ x ∈ P, ∀ j k, A.e j k x = 0) → finrank ℝ P ≤ finrank ℝ (steinberg e) ^ Fintype.card ι := by
  have mod := isModule_core (col := (columns <| K ·)) (S := univ)
  have p (φ : core (columns <| K ·) univ) := isSliced φ.2
  generalize core (columns <| K ·) univ = N at mod p ⊢
  let L (s : ι → Finset LeafGroup) : N →ₗ[ℝ] Fintype.piFinset s → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ .proj 1 ∘ₗ N.subtype
  have fin : FiniteDimensional ℝ N := by
    choose s e using fun c => have := (h c).finite; Building.exists_points (columns (K c))
    exact .of_injective (L s) ((injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext <|
      (p φ).form.eq_zero (eq_zero_of_points (fun c g => e c _ ((p φ).mem c (mem_univ _) g)) (congrFun z)))
  refine ⟨coeffs mod p fun j => mod.isHecke (mod.exists_inner (p · |>.form) j.1 j.2) fun φ e => Subtype.ext ((p φ).form.eq_zero fun g => ?_),
    ⟨(injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext ((p φ).form.eq_zero (congrFun z)), fun φ g k => ?_⟩, fin, fun φ m => ⟨⟨φ, m⟩, rfl⟩, fun P harm => ?_⟩
  · have c := (p φ).form.const j.1 g (i := j.2) fun k => congrArg Subtype.val (e k)
    rw [← update_eq_self j.1 g, c]; simpa [c] using ((h _).mean_eq ((p φ).mem j.1 (mem_univ _) g)).2
  · simp [mean_apply, -Fintype.sum_option, (p φ).form.eq (k _)]
  choose s le sep using fun c => (h c).exists_points
  refine (LinearMap.finrank_le_finrank_of_injective (f := L s ∘ₗ P.subtype) ((injective_iff_map_eq_zero _).2 fun ⟨φ, m⟩ z => Subtype.ext <| Subtype.ext <|
    (p φ).form.eq_zero (eq_zero_of_points (fun c g => sep c _ ((p φ).mem c (mem_univ _) g) (Building.slice c g φ.1) ?_ (slice_base c g _)) (congrFun z)))).trans
      (by simpa [-Fintype.mem_piFinset] using prod_le_pow_card univ _ _ fun c _ => le c)
  refine ⟨(p φ).form.continuous_slice c g, (p φ).form.periodic c g, fun y u k x => ?_, fun y (i, k) => funext fun x => ?_⟩
  · refine .trans (congrArg (φ.1 · _) (funext fun j => ?_)) (congrFun ((p φ).form.level (x := fun j => if j.1 = c then u j.2 else 1)
      (mem_faceStabiliser.2 fun j l _ => by split; exacts [mem_faceStabiliser.1 k _ _ trivial, one_mem _]) _) _)
    by_cases e : j.1 = c <;> simp [e]
  have e (t) := slice_mul c g φ.1 (y, x) i (wallChamber k t)
  have z := congr(Building.slice c g ($(harm φ m (c, i) (k + 1))).1 (y, x))
  simp only [Prod.mk_mul_mk, mul_one] at e
  simp only [mean_apply, step, e]
  simpa [Building.slice, mean_apply, step, -Fintype.sum_option] using z

end SteinbergForms.Definite.Count
