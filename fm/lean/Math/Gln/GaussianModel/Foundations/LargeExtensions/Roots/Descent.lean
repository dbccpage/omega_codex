import Gln.GaussianModel.Foundations.LargeExtensions.Roots.DirectImageTensorRules
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.Foundations.Galois.Field

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Limit Galois Equiv
variable {L Ω : Lin} [World L] [Tensor Ω] {ι : Type} [Finite ι] {S T : Set Site} {X : Ω.Sub ι}

theorem incompleteModel : PreModel₂ L := ⟨World.exists_packing, World.deg_tens, fun D E S X' X Y' Y x' x y' y p' p q' q l l' =>
  ⟨(World.slopes_tens D E x' x y' y p' p q' q l l').1, fun a b m m' H K Z z lo hi => by
    have k := twisted_slopes_add_of_indep D E ⟨p', p, l⟩ ⟨q', q, l'⟩
    have h := mul_le_mul_of_nonneg_left ((hn D).h0_le (w := -a) (C := m) k.left fun Z z lo hi => by linarith [H Z z lo hi]) (sub_nonneg.2 (rk_mono l'))
    have h' := mul_le_mul_of_nonneg_left ((hn E).h0_le (w := a + -(a + b)) (C := m') k.right fun Z z lo hi => by linarith [K Z z lo hi]) (sub_nonneg.2 (rk_mono l))
    linarith [k.h0_le_add a (-(a + b)), (hn fun p => D p.1 + E p.2).le_h0 k.pair z lo hi (-(a + b))]⟩⟩

abbrev induced (ψ : Emb Ω L) (h : ∀ (ι : Type) [Finite ι], Dense {X : Ω.Sub ι | Bdl (ψ X)}) : Degrees Ω where
  divisors := Degrees.divisors L
  Bdl := Bdl.preimage ψ.toHom
  ht X := ht (ψ X)
  vol D X := vol D (ψ X)
  dense := h _
  closed c := (Degrees.closed c).preimage ψ.continuous
  ht_nonneg := ht_nonneg
  ht_top := by simp
  ht_prod x y := by rw [Lax.map_prod]; exact ht_prod x y
  continuous_vol D := (continuous_vol D).comp ψ.continuous
  vol_zero _ := vol_zero _
  vol_bot := by simp
  vol_add _ _ _ := by rw [vol_add, ψ.rk_eq]
  vol_prod _ _ _ _ := by rw [Lax.map_prod, vol_prod]
  vol_diagonal D E := by rw [Hom.map_comap, Lax.map_bot]; exact Degrees.vol_diagonal D E
  exact i x := by simpa using Degrees.exact i x

theorem base_range [Degrees Ω] [Complete Ω] (φ : Ext L Ω) (k : φ.Keeps) (s : Function.Surjective φ.div) : Base (SitedFieldEmbedding.range ⟨φ.toEmb, φ.map_perm⟩).toClass := by
  have d {ι : Type} (D : ι → Ω.Div) : ∃ E : ι → L.Div, (fun i => φ.div (E i)) = D := s.comp_left D
  have t {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sub ι) (Y : L.Sub κ) : (φ X).tens (φ Y) = φ (X.tens Y) := by simp [tens]
  have h0 {ι : Type} [Finite ι] {X Y : L.Sub ι} D (p : IsSubbundlePair X Y) w : (hn fun i => φ.div (D i)).h0 (φ X) (φ Y) w ≤ 1 * (hn D).h0 X Y w :=
    HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map p) fun Z z l l' => le_of_forall_pos_le_add fun ε e => by
      obtain ⟨a, q, h⟩ := exists_bound (D := D) (w := w) (m := (hn D).h0 X Y w + deg D X + w * rk X) p.1 p.2 p.le
        (fun Z z l l' => by linarith [(hn D).le_h0 p z l l' w]) e
      have := k q h Z z
      rw [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this; rw [φ.deg_eq D p.1, φ.rk_eq]; linarith
  have sc {ι : Type} [Finite ι] {X Y : L.Sub ι} D (p : IsSubbundlePair X Y) :=
    HarderNarasimhanLattice.Scales.of_h0 (φ := fun X => φ X) p zero_le_one (fun Z z l l' => by simp [φ.bdl_iff, φ.deg_eq, z, l, l', p.1]) (h0 D p)
  have e {ι : Type} [Finite ι] {X Y : L.Sub ι} (p : IsSubbundlePair X Y) D a : SlopesLe (fun i => φ.div (D i)) (φ X) (φ Y) a ↔ SlopesLe D X Y a :=
    ⟨((sc D p).symm one_ne_zero).le, (sc D p).le⟩
  have st {ι : Type} [Finite ι] {X : L.Sub ι} (b : Bdl X) {a} (p : 0 ≤ a) : Stable a 0 (φ X) ↔ Stable a 0 X := by
    refine ⟨fun h Z z => by simpa [φ.ht_eq, b, z] using h _ (φ.bdl_iff.2 z), fun h Z z => ?_⟩
    have := k (D := 0) (w := 0) (m := -ht X) (R' := X) (R := X) p (fun Z z => by rw [deg_zero, ← dist_eq_excess_add_excess]; linarith [h Z z]) Z z
    simp only [Pi.zero_apply, map_zero, deg_const, ← dist_eq_excess_add_excess] at this; linarith [φ.ht_eq b]
  constructor
  · rintro ι _ _ _ D t ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩ q
    obtain ⟨D, rfl⟩ := d D
    have p : IsSubbundlePair X Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.le⟩
    exact ⟨_, trivial, ((sc D p).step_eq t).symm⟩
  · rintro ι κ _ _ D E S _ _ _ _ ⟨⟨⟨X', -, rfl⟩, x', p'⟩, ⟨⟨X, -, rfl⟩, x, p⟩, l⟩ ⟨⟨⟨Y', -, rfl⟩, y', q'⟩, ⟨⟨Y, -, rfl⟩, y, q⟩, l'⟩
    obtain ⟨D, rfl⟩ := d D; obtain ⟨E, rfl⟩ := d E
    simp only [φ.on_iff, φ.bdl_iff, φ.le_iff] at x' x y' y p' p q' q l l'
    have w := World.slopes_tens D E x' x y' y p' p q' q l l'
    have r := subquotient_tens_sup_tens ⟨p', p, l⟩ ⟨q', q, l'⟩
    constructor <;> simp (disch := in_class) only [t, ← φ.map_sup, ← map_add, φ.deg_eq, φ.rk_eq, e r, e ⟨p', p, l⟩, e ⟨q', q, l'⟩]
    exacts [World.deg_tens D E x y p q, w.1, w.2]
  · rintro ι κ _ _ S _ _ _ _ a ⟨⟨⟨X', -, rfl⟩, x', p'⟩, ⟨⟨X, -, rfl⟩, x, p⟩, l⟩ ⟨⟨⟨Y', -, rfl⟩, y', q'⟩, ⟨⟨Y, -, rfl⟩, y, q⟩, l'⟩ n
    simp only [φ.on_iff, φ.bdl_iff, φ.le_iff] at x' x y' y p' p q' q l l'
    have := incompleteModel (L := L)
    simp only [t, ← φ.map_sup, st, p, p', q, q', n, st (subquotient_tens_sup_tens ⟨p', p, l⟩ ⟨q', q, l'⟩).1 (mul_nonneg zero_le_two n)]
    exact fun a b c d => by simpa using a.span b c d n x' x y' y p' p q' q l l'

structure Descent (j : SitedFieldEmbedding L Ω) (T : Set Site) where
  countable : T.Countable
  av : PartialRankEmbedding (On Tᶜ : Class Ω) L
  directImage_base {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → av (j X) = X
  directImage_perm {ι : Type} [Finite ι] {X : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ T, g s = s) → On Tᶜ X → av (perm g X) = perm g (av X)

namespace Descent
variable {j : SitedFieldEmbedding L Ω} (d : Descent j T)

theorem copy {g} (h : On Tᶜ X) (k : On Tᶜ (perm g X)) : ∃ f, d.av (perm g X) = perm f (d.av X) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable (On.inter h (on_perm.1 k))
  obtain ⟨f, e, e'⟩ := Site.exists_glue₂ c d.countable g 1 (Set.disjoint_left.2 fun _ m => (l m).1)
    (by simpa [Set.disjoint_left, -Set.mem_image_equiv] using fun _ m => (l m).2)
  exact ⟨f, by rw [← On.congr o e, d.directImage_perm e' h]⟩

theorem exists_emb : ∃ ψ : Emb Ω L, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), ∃ g, On Tᶜ (perm g X) ∧ ψ X = d.av (perm g X) := by
  obtain ⟨e⟩ : Nonempty (Site ≃ ↥Tᶜ) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite T (d.countable.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have H (ι : Type) [Finite ι] (X : Ω.Sub ι) : ∃ Y, ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = e s) → Y = perm g X ∧ On Tᶜ Y := by
    obtain ⟨S, c, o⟩ := exists_on X
    obtain ⟨g, h⟩ := Site.exists_extend c (Subtype.val_injective.comp e.injective).injOn
    exact ⟨perm g X, (Site.eventually_subset c).mono fun _ l f k => ⟨On.congr o fun s m => (h s m).trans (k s (l m)).symm,
      on_perm.2 (On.mono o fun s m => Set.mem_preimage.2 (h s m ▸ (e s).2))⟩⟩
  choose F H using H
  have ex {p : Perm Site → Prop} (h : ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = e s) → p g) : ∃ g, p g :=
    let ⟨S, c, h⟩ := Site.exists_large h
    (Site.exists_extend c (Subtype.val_injective.comp e.injective).injOn).imp h
  have ex' {p : Prop} h : p := (ex (p := fun _ => p) h).choose_spec
  refine ⟨d.av.compEmb ⟨.mk' (F _) (fun X Y => ex' ?_) (fun f X => ex' ?_) fun f X => ex' ?_, fun X => ?_⟩
    fun _ _ X => (ex (H _ X)).choose_spec.2, fun X => (ex (H _ X)).imp fun g h => by rw [← h.1]; exact ⟨h.2, rfl⟩⟩
  · filter_upwards [H _ X, H _ Y, H _ (X ⊓ Y)] with S a b c g h; simp [(a g h).1, (b g h).1, (c g h).1]
  · filter_upwards [H _ X, H _ (X.map f)] with S a b g h; simp [(a g h).1, (b g h).1]
  · filter_upwards [H _ X, H _ (X.comap f)] with S a b g h; simp [(a g h).1, (b g h).1]
  · exact (congrArg rk (ex (H _ X)).choose_spec.1).trans (Emb.rk_eq ..)

def emb : Emb Ω L := d.exists_emb.choose

theorem emb_eq {g} (h : On Tᶜ (perm g X)) : ∃ f, d.emb X = perm f (d.av (perm g X)) := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec X
  simpa [perm_mul, emb, e] using d.copy (g := f * g⁻¹) h (by simpa [perm_mul] using o)

theorem emb_off (h : On Tᶜ X) : ∃ f, d.emb X = perm f (d.av X) := by simpa using d.emb_eq (g := 1) (X := X) (by simpa using h)

theorem emb_perm (g) (X : Ω.Sub ι) : ∃ f, d.emb (perm g X) = perm f (d.emb X) := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec X
  simpa [perm_mul, emb, e] using d.emb_eq (g := f * g⁻¹) (X := perm g X) (by simpa [perm_mul] using o)

theorem emb_base (X : L.Sub ι) : ∃ f, d.emb (j X) = perm f X := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec (j X)
  rw [← j.map_perm] at o e; exact ⟨f, e.trans (d.directImage_base (j.on_iff.1 o))⟩

def constants : SubField Ω := ⟨Neutral.preimage d.emb.toHom, closed_neutral.preimage d.emb, fun g X h => by
  obtain ⟨f, e⟩ := d.emb_perm g X; simpa [e] using h⟩

theorem constants_base {X : L.Sub ι} : d.constants (j X) ↔ Neutral X := by obtain ⟨f, e⟩ := d.emb_base X; simp [constants, e]
theorem constants_off (h : On Tᶜ X) : d.constants X ↔ Neutral (d.av X) := by obtain ⟨f, e⟩ := d.emb_off h; simp [constants, e]

private theorem same {X Y : L.Sub ι} (h : ∃ f, Y = perm f X) : (Bdl Y ↔ Bdl X) ∧ (Bdl X → ht Y = ht X) ∧ ∀ D, vol D Y = vol D X := by
  obtain ⟨f, rfl⟩ := h; exact ⟨subbundle_perm_iff f, ht_perm f, fun D => vol_perm f D X⟩

theorem exists_degrees [Complete Ω] (gen : j.range ⊔ d.constants = ⊤) : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧
    φ.Keeps ∧ Function.Surjective φ.div ∧ d.constants.toClass ≤ Neutral ∧
    ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, On Tᶜ X → (Bdl (j (d.av X)) ↔ Bdl X) ∧ (Bdl X → ∀ D, deg D (j (d.av X)) = deg D X) := by
  have base {ι : Type} [Finite ι] (X : L.Sub ι) :
      (Bdl (d.emb (j X)) ↔ Bdl X) ∧ (Bdl X → ht (d.emb (j X)) = ht X) ∧ ∀ D, vol D (d.emb (j X)) = vol D X := same (d.emb_base X)
  let _ := induced d.emb fun ι _ X => by
    have : (j.range ⊔ d.constants).toClass ≤ (Bdl.preimage d.emb.toHom).closure := by
      rw [sup_eq_iSup, SubField.iSup_toClass]
      refine (Class.closed_closure _).closure_le.2 (iSup_le ?_)
      rintro (_ | _) _ _ _ h
      · exact Class.le_closure _ h.1
      · obtain ⟨Y, -, rfl⟩ := h
        exact map_mem_closure (f := fun X => j X) j.continuous (Degrees.dense Y) fun Z z => (base Z).1.2 z
    exact (gen ▸ this) trivial
  have i : Invariant Ω := ⟨fun g X => (same (d.emb_perm g X)).1.2, fun g X => (same (d.emb_perm g X)).2.1, fun g D X => (same (d.emb_perm g X)).2.2 D⟩
  let φ : Ext L Ω := ⟨j.toEmb, (base _).1, (base _).2.1, .id, fun _ _ => rfl, fun _ => rfl, fun D X => (base X).2.2 D, j.map_perm⟩
  have k : φ.Keeps := fun ι _ D w a m R' R _ h Z z => by
    obtain ⟨g, e⟩ := d.emb_base (R'.prod R)
    simp only [Lax.map_prod, prod_inj] at e
    have := h (perm g⁻¹ (d.emb Z)) ((subbundle_perm_iff _).2 z)
    rwa [deg_perm (L := L) _ _ z, ← (perm g).excess_hom_eq _ R, ← (perm g).excess_hom_eq R', perm_perm_inv, ← e.1, ← e.2, Emb.excess_hom_eq, Emb.excess_hom_eq, Emb.rk_eq, Emb.rk_eq] at this
  refine ⟨_, i, φ, rfl, k, Function.surjective_id, fun _ _ _ h => h, fun o => ?_⟩
  obtain ⟨p, q, r⟩ := same (d.emb_off o)
  exact ⟨φ.bdl_iff.trans p.symm, fun b D => (φ.deg_eq D (p.1 b)).trans (congrArg₂ (· - ·) (r D) (q (p.1 b))).symm⟩

end Descent
end GaussianFoundations.Roots
