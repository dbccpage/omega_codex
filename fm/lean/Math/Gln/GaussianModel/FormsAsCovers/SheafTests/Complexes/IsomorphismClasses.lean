import Gln.GaussianModel.FormsAsCovers.SheafTests.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutMassBound
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.ConesCommute

noncomputable section
namespace FormsAsCovers.Tests.Cox
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {R : Type} [Ring R] [BigLength R] {g g' : G} {M N X Y : 𝔸.Mod R} {u D : P → ℝ}

def deg : (P → ℝ) →ₗ[ℝ] G := (K.ord.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 K.injective)).choose

@[simp] theorem deg_ord (g : G) : K.deg (K.ord g) = g := congr($((K.ord.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 K.injective)).choose_spec) g)

open Classical in
@[simps g] def form (g : G) : Form 𝒜 :=
  ⟨g, if 0 ≤ K.ord g then K.eqn g else 0, by split; exacts [K.eqn_mem ‹_›, zero_mem _], by split; exacts [K.central ‹_›, .zero_left]⟩

theorem form_zero : K.form 0 = 1 := form_ext rfl (by simp [form, K.eqn_zero]; rfl)

theorem form_add (h : 0 ≤ K.ord g) (h' : 0 ≤ K.ord g') : K.form (g + g') = K.form g * K.form g' :=
  form_ext rfl (by simp [form, h, h', add_nonneg h h', K.eqn_add h h'])

theorem form_sub (h : 0 ≤ K.ord g) (l : K.ord g ≤ K.ord g') : K.form g * K.form (g' - g) = K.form g' := by rw [← K.form_add h (by simpa), add_sub_cancel]

theorem form_smul (h : 0 ≤ K.ord g) (n : ℕ) : K.form ((n : ℝ) • g) = K.form g ^ n := by
  rw [Nat.cast_smul_eq_nsmul]
  induction n with
  | zero => rw [zero_smul, pow_zero, form_zero]
  | succ n ih => rw [succ_nsmul, K.form_add (by rw [map_nsmul]; exact nsmul_nonneg h n) h, ih, pow_succ]

theorem noZero (h : K.ord g ⊓ K.ord g' = 0) : 𝔸.NoZero {(K.form g).x, (K.form g').x} := by simpa [form, le_inf_iff.1 h.ge] using K.apart h

variable (𝔸 R) in
def IsomorphismClass : Type 1 := Quotient (isIsomorphicSetoid (𝔸.Mod R))

def ob (M : 𝔸.Mod R) : IsomorphismClass 𝔸 R := Quotient.mk _ M

def IsomorphismClass.out (M : IsomorphismClass 𝔸 R) : 𝔸.Mod R := Quotient.out M

theorem isoClass_out (M : IsomorphismClass 𝔸 R) : ob M.out = M := Quotient.out_eq _
theorem ob_eq_ob_iff_nonempty_iso : ob M = ob N ↔ Nonempty (M ≅ N) := Quotient.eq
def outIso (M : 𝔸.Mod R) : (ob M).out ≅ M := (ob_eq_ob_iff_nonempty_iso.1 (isoClass_out _)).some

@[elab_as_elim, induction_eliminator] theorem IsomorphismClass.ind {Q : IsomorphismClass 𝔸 R → Prop} (h : ∀ M, Q (ob M)) (M) : Q M := isoClass_out M ▸ h _

def IsomorphismClass.Ext (A B C : IsomorphismClass 𝔸 R) : Prop := IsExt A.out B.out C.out
def IsomorphismClass.mass (M : IsomorphismClass 𝔸 R) : ℝ := ‖M.out‖
def IsomorphismClass.twist (g : G) (M : IsomorphismClass 𝔸 R) : IsomorphismClass 𝔸 R := ob ((tw g).obj M.out)
def IsomorphismClass.cone (y : Form 𝒜) (M : IsomorphismClass 𝔸 R) : IsomorphismClass 𝔸 R := (ob (res y M.out)).twist (-y.g)
def Killed (D : P → ℝ) (M : IsomorphismClass 𝔸 R) : Prop := ∃ g, 0 ≤ K.ord g ∧ K.ord g ≤ D ⊔ 0 ∧ Kills (K.form g) (𝟙 M.out.obj)

variable (R) in
abbrev objects (C : ℕ) : Objects P :=
  ⟨IsomorphismClass 𝔸 R, IsomorphismClass.Ext, IsomorphismClass.mass, K.Killed, fun u => IsomorphismClass.twist (K.deg u), fun D => IsomorphismClass.cone (K.form (K.deg D)), K.nef.map K.ord, K.ord 𝔸.h, C⟩

theorem ext_zero_iff (h : IsZero Y) : IsExt M N Y ↔ Nonempty (M ≅ N) :=
  ⟨fun ⟨f, _, t⟩ => ⟨@asIso _ _ _ _ f (t.isIso_left.2 h)⟩, fun ⟨e⟩ => (IsExt.id_zero M h).iso₂ e⟩

def resIso (y : Form 𝒜) (e : M ≅ N) : res y M ≅ res y N :=
  ObjectProperty.isoMk _ (coneCongr ((isFin _).ι.mapIso e) ((𝔸.twist R y.g).mapIso ((isFin _).ι.mapIso e)) (comp_times _).symm).symm

@[simp] theorem ext_ob_iff_isExt : (ob X).Ext (ob M) (ob Y) ↔ IsExt X M Y :=
  ⟨(IsExt.of_iso · (outIso _) (outIso _) (outIso _)), (·.of_iso (outIso _).symm (outIso _).symm (outIso _).symm)⟩

@[simp] theorem mass_isoClass : (ob M).mass = ‖M‖ := FinPart.isNorm.iso (outIso M)
@[simp] theorem twist_isoClass : (ob M).twist g = ob ((tw g).obj M) := ob_eq_ob_iff_nonempty_iso.2 ⟨(tw g).mapIso (outIso M)⟩
theorem cone_isoClass {y : Form 𝒜} : (ob M).cone y = (ob (res y M)).twist (-y.g) := by rw [IsomorphismClass.cone, ob_eq_ob_iff_nonempty_iso.2 ⟨resIso y (outIso M)⟩]

theorem IsomorphismClass.twist_twist (M : IsomorphismClass 𝔸 R) : (M.twist g').twist g = M.twist (g + g') := by
  induction M with | _ M => simp only [twist_isoClass]; exact ob_eq_ob_iff_nonempty_iso.2 ⟨twAdd M (add_comm ..)⟩

theorem IsomorphismClass.cone_twist (M : IsomorphismClass 𝔸 R) (y : Form 𝒜) : (M.twist g).cone y = (M.cone y).twist g := by
  induction M with | _ M =>
  have : ob (res y ((tw g).obj M)) = (ob (res y M)).twist g := by rw [twist_isoClass]; exact ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (coneTwist y g M.obj)⟩
  rw [twist_isoClass, cone_isoClass, cone_isoClass, this, twist_twist, twist_twist, add_comm]

theorem killed_ob_iff : K.Killed D (ob M) ↔ ∃ g, 0 ≤ K.ord g ∧ K.ord g ≤ D ⊔ 0 ∧ Kills (K.form g) (𝟙 M.obj) :=
  have e := (isFin _).ι.mapIso (outIso M)
  exists_congr fun _ => and_congr_right' <| and_congr_right' ⟨kills_iso e, kills_iso e.symm⟩

theorem killed_ord (h : 0 ≤ K.ord g) : K.Killed (K.ord g) (ob M) ↔ Kills (K.form g) (𝟙 M.obj) := by
  rw [killed_ob_iff, sup_of_le_left h]
  exact ⟨fun ⟨_, p, l, k⟩ => k.of_dvd ⟨_, (K.form_sub p l).symm⟩, fun k => ⟨g, h, le_rfl, k⟩⟩

theorem Killed.mono {K : Cox 𝔸 P} {M : IsomorphismClass 𝔸 R} {D'} (h : K.Killed D M) (l : ∀ p, 0 < D p → D p ≤ D' p) : K.Killed D' M :=
  h.imp fun _ ⟨a, b, c⟩ => ⟨a, b.trans fun p => by have := l p; dsimp; grind, c⟩

variable {C : ℕ}

theorem liesOn_ord (h : 0 ≤ K.ord g) : (K.objects R C).LiesOn (K.ord g) (ob M) ↔ Nil (K.form g) M.obj := by
  rw [nil_iff]
  refine exists_congr fun n => ?_
  rw [← K.form_smul h, ← K.killed_ord (by rw [map_smul]; exact smul_nonneg n.cast_nonneg h), map_smul]

theorem mem_div : u ∈ (K.objects R C).Div ↔ ∃ g, K.ord g = u := by
  refine ⟨fun h => (Submodule.span_le (p := K.ord.range)).2 (Set.image_subset_range K.ord K.nef) h, ?_⟩
  rintro ⟨g, rfl⟩
  obtain ⟨c, h⟩ := K.absorbs g
  have m {g} (h : g ∈ K.nef) : K.ord g ∈ (K.objects R C).Div := Submodule.subset_span ⟨g, h, rfl⟩
  simpa using sub_mem (Submodule.smul_mem _ c (m K.mem)) (m h)

theorem of_eff (h : (K.objects R C).Eff D) : ∃ g, 0 ≤ K.ord g ∧ K.ord g = D := let ⟨g, e⟩ := K.mem_div.1 h.1; ⟨g, e ▸ h.2, e⟩

theorem deg_mem (h : u ∈ K.nef.map K.ord) : K.deg u ∈ K.nef := by obtain ⟨g, h, rfl⟩ := h; exact (K.deg_ord g).symm ▸ h

theorem built {Q Q' c} (h : Pieces (‖·‖) Q c M) (q : ∀ N, Q N → Q' (ob N)) : (K.objects R C).Built Q' c (ob M) := by
  induction h with
  | zero z l => exact .zero (mass_isoClass.trans (FinPart.isNorm.zero z)) l
  | of m l => exact .of (q _ m) (mass_isoClass.trans_le l)
  | ext t _ _ l a c => exact .ext (ext_ob_iff_isExt.2 t) a c l

end FormsAsCovers.Tests.Cox
