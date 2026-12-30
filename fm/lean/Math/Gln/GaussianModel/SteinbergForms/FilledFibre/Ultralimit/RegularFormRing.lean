import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.UnitsLargeSets

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type} (V : ValuedPow 𝒰 1 K)
  [IsScaled V] {D E : Divisor n} {a b : I → X → Bop K} {f f' : (I → X) → Bop V.K} {S : Set Site}

theorem limFun_perm (g : Equiv.Perm Site) (a : I → X → Bop K) : limFun V (g • a) = g • limFun V a := funext fun _ => limitBoundedOperator_perm ..

theorem RegularFormGerms.copy_mem (Z : RegularFormGerms n K 𝒰 X Λ) {g : Equiv.Perm Site} (h : a ∈ Z.regular D) (o : ∀ i, Off Z.sites (g • a i)) : g • a ∈ Z.regular D := by
  obtain ⟨R, l, c, r⟩ := Z.exists_on h
  obtain ⟨τ, x, y⟩ := Site.exists_glue₂ (T := R ∩ g ⁻¹' Z.sitesᶜ) Z.countable (c.mono Set.inter_subset_left) 1 g
    (Set.disjoint_right.2 fun _ m => l m.1) (Set.disjoint_right.2 (by rintro _ ⟨s, m, rfl⟩; simpa using m.2))
  convert Z.perm_mem h x using 1
  funext i z
  have : (a i z).On (g ⁻¹' Z.sitesᶜ) := by simpa [Equiv.image_eq_preimage_symm] using (o i z).perm g⁻¹
  change g • a i z = τ • a i z
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact Bop.On.fixed (On.inter (r i z) this) fun s m => by simp [← y s m]

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) {v : Λ}

theorem limited_large (h : Z.Fine a) : ∀ᶠ x in Z.large V, Limited 𝒰 fun i => a i (x i) := let ⟨W, h⟩ := h.limited; eventually_of_mem (Z.pts_large V W) h

theorem limFun_add (h : Z.Fine a) (k : Z.Fine b) : limFun V a + limFun V b =ᶠ[Z.large V] limFun V (a + b) := by
  filter_upwards [Z.limited_large V h, Z.limited_large V k] with _ h k using (limitBoundedOperator_add V h k).symm

theorem limFun_mul (h : Z.Fine a) (k : Z.Fine b) : limFun V a * limFun V b =ᶠ[Z.large V] limFun V (a * b) := by
  filter_upwards [Z.limited_large V h, Z.limited_large V k] with _ h k using (limitBoundedOperator_mul V h k).symm

structure IsForm (D : Divisor n) (f : (I → X) → Bop V.K) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ x, (f x).On S
  out : ∃ g : Equiv.Perm Site, ∃ a ∈ Z.regular D, f =ᶠ[Z.large V] g • limFun V a

theorem isForm (h : a ∈ Z.regular D) : Z.IsForm V D (limFun V a) :=
  ⟨(Z.fine h).sites.imp fun _ h => ⟨h.1, fun _ => on_limitBoundedOperator V (.of_forall fun _ => h.2 ..)⟩, 1, a, h, by simp⟩

namespace IsForm
variable {V Z}

protected theorem perm (h : Z.IsForm V D f) (τ : Equiv.Perm Site) : Z.IsForm V D (τ • f) :=
  let ⟨⟨_, s, o⟩, g, a, m, e⟩ := h; ⟨⟨_, s.image τ, fun x => (o x).perm τ⟩, τ * g, a, m, e.mono fun _ e => by simp [e, mul_smul]⟩

theorem exists_rep (h : Z.IsForm V D f) (c : S.Countable) (l : Z.sites ⊆ S) (o : Off S f) :
    ∃ a ∈ Z.regular D, (∀ i, Off S (a i)) ∧ f =ᶠ[Z.large V] limFun V a := by
  obtain ⟨⟨T, t, x⟩, g, a, m, e⟩ := h
  obtain ⟨R, r, y⟩ := (Z.fine m).sites
  obtain ⟨τ, k, s⟩ := exists_perm_away (A := T ∩ Sᶜ) (t.mono Set.inter_subset_left) (r.image g) c Set.inter_subset_right
  have O (i) : Off S ((τ * g) • a i) := fun z => by simpa [mul_smul] using (((y i z).perm g).perm τ).mono s
  refine ⟨_, Z.copy_mem m fun i => (O i).mono l, O, e.mono fun z e => ?_⟩
  rw [limFun_perm, mul_smul, Pi.smul_apply, ← e]; exact (Bop.On.fixed (On.inter (x z) (o z)) k).symm

theorem map₂ {F} (φ : Bop V.K → Bop V.K → Bop V.K) (o : ∀ {S x y}, x.On S → y.On S → (φ x y).On S) (p : ∀ (g : Equiv.Perm Site) x y, g • φ x y = φ (g • x) (g • y))
    (r : ∀ a ∈ Z.regular D, ∀ b ∈ Z.regular E, ∃ c ∈ Z.regular F, ∀ᶠ x in Z.large V, φ (limFun V a x) (limFun V b x) = limFun V c x)
    (h : Z.IsForm V D f) (k : Z.IsForm V E f') : Z.IsForm V F fun x => φ (f x) (f' x) := by
  obtain ⟨⟨S, s, x⟩, T, t, y⟩ := And.intro h.sites k.sites
  obtain ⟨g, -, l⟩ := exists_perm_away Set.countable_empty (s.union t) Z.countable (by simp)
  obtain ⟨a, m, -, e⟩ := (h.perm g).exists_rep Z.countable le_rfl fun z => (Bop.On.perm (On.inl (x z)) g).mono l
  obtain ⟨b, m', -, e'⟩ := (k.perm g).exists_rep Z.countable le_rfl fun z => (Bop.On.perm (On.inr (y z)) g).mono l
  obtain ⟨c, m, r⟩ := r a m b m'
  refine ⟨⟨_, s.union t, fun z => o (On.inl (x z)) (On.inr (y z))⟩, g⁻¹, c, m, ?_⟩
  filter_upwards [e, e', r] with z e e' r
  simp [← r, ← e, ← e', p]

protected theorem mul : Z.IsForm V D f → Z.IsForm V E f' → Z.IsForm V (D + E) (f * f') :=
  map₂ (· * ·) .mul smul_mul' fun _ h _ k => ⟨_, Z.mul_mem h k, Z.limFun_mul V (Z.fine h) (Z.fine k)⟩

protected theorem add : Z.IsForm V D f → Z.IsForm V D f' → Z.IsForm V D (f + f') :=
  map₂ (· + ·) .add smul_add fun _ h _ k => ⟨_, add_mem h k, Z.limFun_add V (Z.fine h) (Z.fine k)⟩

end IsForm

theorem exists_const {c : Bop V.K} (o : c.On Z.sitesᶜ) : ∃ a : I → Bop K, (fun i _ => a i) ∈ Z.regular 0 ∧ limitBoundedOperator V a = c := by
  obtain ⟨a, l, e⟩ := exists_limitBoundedOperator V c
  obtain ⟨⟨A, s, n, x⟩, R, r, y⟩ := And.intro (On.exists_countable o) l.sites
  obtain ⟨g, f, s⟩ := exists_perm_away n r Z.countable s
  exact ⟨_, Z.const_mem (l.perm g) fun i => ((y i).perm g).mono s, by rw [limitBoundedOperator_perm, e, Bop.On.fixed x f]⟩

theorem isForm_const (c : Bop V.K) : Z.IsForm V 0 fun _ => c := by
  obtain ⟨S, s, o⟩ := c.exists_on
  obtain ⟨g, -, l⟩ := exists_perm_away Set.countable_empty s Z.countable (by simp)
  obtain ⟨a, m, e⟩ := Z.exists_const V ((o.perm g).mono l)
  exact ⟨⟨S, s, fun _ => o⟩, g⁻¹, _, m, .of_forall (by simp [limFun, e])⟩

abbrev forms : Forms n V.K where
  Pt := I → X
  large := Z.large V
  ord := Z.ord
  ord_coord := let ⟨W, h⟩ := Z.ord_coord; eventually_of_mem (Z.pts_large V W) h
  forms D := { carrier := {f | Z.IsForm V D f}, add_mem' := .add
               zero_mem' := ⟨⟨∅, by simp⟩, 1, 0, zero_mem _, .of_forall (by simp [limFun])⟩
               neg_mem' h := by simpa [Pi.mul_def, Pi.neg_def] using (Z.isForm_const V (-1)).mul h }
  forms_mono := fun _ _ l _ ⟨s, g, a, m, e⟩ => ⟨s, g, a, Z.regular_mono l m, e⟩
  const_mem := Z.isForm_const V
  mul_mem := IsForm.mul
  perm_mem g h := IsForm.perm h g
  exists_on := IsForm.sites
  bounded := fun ⟨_, g, a, m, e⟩ => (Z.bounded m).imp fun C ⟨W, h⟩ => by
    filter_upwards [e, Z.pts_large V W] with x e m
    rw [e, Pi.smul_apply, Bop.norm_perm]; exact norm_limitBoundedOperator_le V (h x m)

theorem value_congr (h : a ∈ Z.regular D) (k : b ∈ Z.regular E) (e : limFun V a =ᶠ[Z.large V] limFun V b) : Z.value V v a = Z.value V v b := by
  have F := Z.fine (sub_mem (Z.regular_mono (le_sup_left (b := E)) h) (Z.regular_mono le_sup_right k))
  have z : ∀ᶠ x in Z.large V, limFun V (a - b) x = 0 := by
    filter_upwards [Z.limFun_add V F (Z.fine k), e] with x l e; simpa [e] using l
  have : Z.value V v (a - b) = 0 := norm_le_zero_iff.1 <| Bop.norm_le_of_forall le_rfl fun t _ => Bop.deep_iff.1 <| deep_of_lenIn fun s => by
    rw [Z.lenIn_value V v F]
    exact (Weight.mono_ae (f := fun x => lenIn s t (limFun V (a - b) x)) (g := fun _ => 0) _
      ((z.filter_mono (Z.ae_le_large V v)).mono fun _ z => by simp [z, lenIn])).trans (by simp)
  simpa [this] using Z.value_add V v F (Z.fine k)

def val (f : (I → X) → Bop V.K) (v : Λ) : Bop V.K := Z.value V v (Classical.epsilon fun a => ∃ D, a ∈ Z.regular D ∧ f =ᶠ[Z.large V] limFun V a)

theorem val_eq (h : a ∈ Z.regular D) (e : f =ᶠ[Z.large V] limFun V a) : Z.val V f v = Z.value V v a :=
  let ⟨_, k, l⟩ := Classical.epsilon_spec (p := fun a => ∃ D, a ∈ Z.regular D ∧ f =ᶠ[Z.large V] limFun V a) ⟨a, D, h, e⟩
  Z.value_congr V k h (l.symm.trans e)

theorem exists_val (h : Z.IsForm V D f) (o : Off Z.sites f) : ∃ a ∈ Z.regular D, f =ᶠ[Z.large V] limFun V a ∧ Z.val V f = (Z.value V · a) :=
  let ⟨a, m, _, e⟩ := h.exists_rep Z.countable le_rfl o; ⟨a, m, e, funext fun _ => Z.val_eq V m e⟩

variable {Z}

abbrev Twigs.source (T : Z.Twigs) : Source n V.K Λ where
  toForms := Z.forms V
  toJets := Z.toJets V
  metric := Z.metric
  gauss_metric := Z.gauss_metric
  mean := Z.mean
  ae_le := Z.ae_le_large V
  height_eq v D := Z.ae_mean v (Z.height_eq v · D)
  value := Z.val V
  value_add := fun ⟨D, h⟩ ⟨E, k⟩ x y => funext fun v => by
    obtain ⟨⟨a, h, e, p⟩, b, k, f, q⟩ := And.intro (Z.exists_val V h x) (Z.exists_val V k y)
    rw [Z.val_eq V (add_mem (Z.regular_mono (le_sup_left (b := E)) h) (Z.regular_mono le_sup_right k))
      ((e.add f).trans (Z.limFun_add V (Z.fine h) (Z.fine k))), p, q]
    exact Z.value_add V v (Z.fine h) (Z.fine k)
  value_mul := fun ⟨D, h⟩ ⟨E, k⟩ x y => funext fun v => by
    obtain ⟨⟨a, h, e, p⟩, b, k, f, q⟩ := And.intro (Z.exists_val V h x) (Z.exists_val V k y)
    rw [Z.val_eq V (Z.mul_mem h k) ((e.mul f).trans (Z.limFun_mul V (Z.fine h) (Z.fine k))), p, q]
    exact Z.value_mul V v (Z.fine h) (Z.fine k)
  value_const o := funext fun v => by
    obtain ⟨a, m, rfl⟩ := Z.exists_const V o
    exact (Z.val_eq V m .rfl).trans (Z.value_const V v a)
  value_perm := fun {_ g} ⟨D, h⟩ x f => funext fun v => by
    obtain ⟨a, h, e, p⟩ := Z.exists_val V h x
    rw [Z.val_eq V (Z.perm_mem h f) (limFun_perm V g a ▸ e.const_smul g), p]; exact Z.value_perm V v f
  lenIn_value := fun v s t ⟨D, h⟩ x => by
    obtain ⟨a, h, e, p⟩ := Z.exists_val V h x
    rw [p, Z.lenIn_value V v (Z.fine h)]
    exact Weight.congr_ae _ ((e.filter_mono (Z.ae_le_large V v)).mono fun _ e => by rw [e])
  rank_value := fun v ⟨D, h⟩ x => by
    obtain ⟨a, h, e, p⟩ := Z.exists_val V h x
    rw [p, Z.rank_value V v (Z.fine h)]
    exact Weight.congr_ae _ ((e.filter_mono (Z.ae_le_large V v)).mono fun _ e => by rw [e])
  len_jets := fun v E s t ⟨D, h⟩ x => by
    obtain ⟨a, h, -, p⟩ := Z.exists_val V h x
    simp only [p, range_jet, rk_one]
    obtain l | l := le_total s t
    · have := len_eq_of_le_right _ (ball_le_ball l) (FilledFibreForms.diag_within (Z.value V v a) (lat_within_ball (Z.space V v E) 0))
      have k := Z.len_jets V v (Z.fine h) E
      simp only [Blow.one_act, RingHom.comp_apply] at k
      rw [k, k] at this; rw [lenIn_of_le l]; linarith
    · rw [lenIn_of_ge l, mul_zero]; exact len_of_le (inf_le_of_right_le (ball_le_ball l))
  maximum {D f t} v h x l := by
    obtain ⟨a, h, e, p⟩ := Z.exists_val V h x
    obtain ⟨c, m, k⟩ := Z.exists_const V (Bop.on_power _ (-t))
    obtain ⟨u, U, s⟩ := T.exists_unit V (A := Unit) (v := v) (fun _ => zero_add D ▸ Z.mul_mem m h) fun _ => by
      rw [Z.value_mul V v (Z.fine m) (Z.fine h), value_const, k]; exact (Deep.power _).mul (p ▸ l :)
    obtain ⟨s, F, r⟩ := s ()
    filter_upwards [e, Z.limFun_mul V (Z.fine m) (Z.fine h), mem_inf_of_left r, mem_inf_of_left (T.deep_limFun V F), Z.unit_large V U] with x e q r d U
    rw [← r, Bop.deep_iff, Pi.mul_apply, Bop.lattice_mul_unit U, ← q, Pi.mul_apply, ← e, show limFun V (fun i _ => c i) x = _ from k,
      FilledFibreForms.lattice_power_mul, twist_le_iff, neg_neg, twist_ball] at d
    exact FilledFibreForms.norm_le_iff_ball.2 d
  exists_act h x := let ⟨_, h, _, p⟩ := Z.exists_val V h x; p ▸ Z.exists_carries V h

end Stages
end SteinbergForms.Filling
