import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.Gauge
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Basic

noncomputable section
namespace SteinbergForms.Canonical.Sequence.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.FilledFibreForms Lifting Filter Canonical.Limit Poles
open SteinbergRankThree (Bop)
open scoped NNRat
variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit) {Z : ∀ i, (𝒴.Y i).Pt → Bool} {S T : Set Site} {c : ℝ}

theorem _root_.SteinbergForms.Filling.Fibre.Toric.Separated.exists_off {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] {𝒯 : Y.Toric G} {Z R} {δ : ℝ}
    (sep : 𝒯.Separated Z q R) (cT : T.Countable) (p : 0 < δ) (k) : ∃ s : Bool → _, (∀ p, Y.Integral ((2 * δ) • Divisor.term q k) (s p) ∧ Off T (s p) ∧
      Y.Low (if Z · = p then δ * R else 0) (s p)) ∧ 𝒯.Peaks q R k (s true + s false) := by
  obtain ⟨s, h, peak⟩ := sep δ p k
  obtain ⟨g, -, o⟩ := Y.exists_perm_off (a := Empty.elim) cT nofun nofun fun p => ⟨_, (h p).1.mem⟩
  refine ⟨(g • s ·), fun p => ⟨(h p).1.perm g, o p, (h p).2.perm g⟩, ?_⟩
  rw [← smul_add]; exact ⟨fun a b c => (peak.deep a b c).mono fun _ h => h.perm g, fun a => (Frames.List.length_perm ..).trans (peak.unit a)⟩

omit [NeZero n] in
theorem _root_.SteinbergForms.Canonical.Sequence.hasRationals (𝒴 : Sequence n V) [h : ∀ i, HasRationals (K i)] : HasRationals V.K := by
  have := 𝒴.countable
  choose q le using fun i => (h i).out
  have d (x) : ∀ᶠ i in 𝒰, SteinbergRankThree.Bop.Deep (0 * M i) (q i x) := .of_forall fun i => by simpa [SteinbergRankThree.Bop.Deep] using le i x
  choose r g using fun x => exists_goes 𝒴.scaled (d x)
  exact ⟨.mk' ⟨⟨r, (g 1).unique .one (by simp)⟩, fun x y => (g _).unique ((g x).mul (g y)) (by simp)⟩ fun x y => (g _).unique ((g x).add (g y)) (by simp),
    fun x => by simpa [SteinbergRankThree.Bop.Deep] using! (g x).deep 𝒴.scaled (d x)⟩

def Lim (a : ∀ i, (𝒴.Y i).Germ) (g : L.Germ) : Prop :=
  ∃ (b : 𝒴.Fun) (f : L.Pt → Bop V.K), (fun i => ↑(b i)) = a ∧ ↑f = g ∧ ∀ᶠ x in L.large, Goes V (fun i => b i (L.pt x i)) (f x)

theorem ae_of {p : ∀ i, (𝒴.Y i).Pt → Prop} (h : ∀ i, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, p i y) : ∀ᶠ x in L.gauss.mean.ae, ∀ᶠ i in 𝒰, p i (L.pt x i) := by
  have := (Weight.ae_ulim_iff_tendsto_prob_zero (𝒰 := 𝒰) (fun i => (𝒴.Y i).gauss.mean) (p := p)).2 (tendsto_const_nhds.congr fun i => ((Weight.ae_iff _).1 (h i)).symm)
  rwa [← L.mean_eq, Weight.ae_map] at this

variable {L} {a b : ∀ i, (𝒴.Y i).Germ} {f g : L.Germ}

namespace Lim
theorem add : L.Lim a f → L.Lim b g → L.Lim (a + b) (f + g) := by
  rintro ⟨a, f, rfl, rfl, h⟩ ⟨b, g, rfl, rfl, k⟩; exact ⟨a + b, f + g, rfl, rfl, (h.and k).mono fun _ h => h.1.add h.2⟩

theorem mul : L.Lim a f → L.Lim b g → L.Lim (a * b) (f * g) := by
  rintro ⟨a, f, rfl, rfl, h⟩ ⟨b, g, rfl, rfl, k⟩; exact ⟨a * b, f * g, rfl, rfl, (h.and k).mono fun _ h => h.1.mul h.2⟩

theorem neg : L.Lim a f → L.Lim (-a) (-f) := by rintro ⟨a, f, rfl, rfl, h⟩; exact ⟨-a, -f, rfl, rfl, h.mono fun _ => .neg⟩
theorem zero : L.Lim 0 0 := ⟨0, 0, rfl, rfl, .of_forall fun _ => Goes.zero⟩
theorem one : L.Lim 1 1 := ⟨1, 1, rfl, rfl, .of_forall fun _ => Goes.one⟩

theorem unique : L.Lim a f → L.Lim a g → f = g := by
  rintro ⟨a, f, rfl, rfl, h⟩ ⟨b, g, e, rfl, k⟩
  exact Germ.coe_eq.2 (by filter_upwards [h, k, L.large_of fun i => Germ.coe_eq.1 (congrFun e i).symm] with _ h k e using h.unique k e)

theorem low {p t} (h : ∀ i, (𝒴.Y i).Low (if Z i · = p then t * M i else 0) (a i)) : L.Lim a f → L.Low (if L.side Z · = p then t else 0) f := by
  rintro ⟨a, f, rfl, rfl, k⟩
  refine Fibre.low_coe.2 ?_
  filter_upwards [L.gauss.ae_le k, L.ae_of fun i => Fibre.low_coe.1 (h i)] with x k h
  have : ∀ᶠ i in 𝒰, Z i (L.pt x i) = L.side Z x := by
    by_cases h : ∀ᶠ i in 𝒰, Z i (L.pt x i) = true; exacts [by simp [side, h], by simpa [side, h] using Ultrafilter.eventually_not.2 h]
  exact Goes.deep 𝒴.scaled k (by filter_upwards [this, h] with i e h; simpa only [SteinbergRankThree.Bop.Deep, e, ite_mul, zero_mul] using h)
end Lim

variable (L)

theorem exists_lim {D} (z : ∀ i, (𝒴.Y i).gauss.height D = 0) (h : ∀ i, a i ∈ (𝒴.Y i).sec S D) : ∃ g ∈ L.sec S D, L.Lim a g := by
  choose b int o e using h
  have d (i) : ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, SteinbergRankThree.Bop.Deep (0 * M i) (b i y) :=
    (Fibre.integral_iff.2 (int i)).vanishes.ae.mono fun _ l => Bop.deep_iff.2 (by simpa [z] using l)
  obtain ⟨f, m, p, k⟩ := L.exists_form (D := D) ⟨⟨_, fun i => ⟨le_rfl, (int i).mem⟩, tendsto_const_nhds⟩, d⟩ o
  refine ⟨f, ⟨f, Fibre.integral_iff.1 ((L.gauss.vanishes_iff_ae (t := 0) m).2 ?_).integral, p, rfl⟩, b, f, funext e, rfl, k⟩
  filter_upwards [L.gauss.ae_le k, L.ae_of d] with x k d
  simpa [L.height_eq] using Bop.deep_iff.1 (Goes.deep 𝒴.scaled k d)

variable (S) in
def conv : Subring (∀ i, (𝒴.Y i).Germ) where
  carrier := {a | ∃ g ∈ L.germs S, L.Lim a g}
  zero_mem' := ⟨0, zero_mem _, .zero⟩
  one_mem' := ⟨1, one_mem _, .one⟩
  neg_mem' := fun ⟨_, m, h⟩ => ⟨_, neg_mem m, h.neg⟩
  add_mem' := fun ⟨_, m, h⟩ ⟨_, o, k⟩ => ⟨_, add_mem m o, h.add k⟩
  mul_mem' := fun ⟨_, m, h⟩ ⟨_, o, k⟩ => ⟨_, mul_mem m o, h.mul k⟩

variable (S) in
theorem exists_hom : ∃ φ : L.conv S →+* L.Germ, ∀ a, φ a ∈ L.germs S ∧ L.Lim a (φ a) := by
  choose φ m h using fun a : L.conv S => a.2
  exact ⟨⟨⟨⟨φ, (h 1).unique .one⟩, fun a b => (h _).unique ((h a).mul (h b))⟩, (h 0).unique .zero, fun a b => (h _).unique ((h a).add (h b))⟩, fun a => ⟨m a, h a⟩⟩

variable [∀ i, HasRationals (K i)] (cT : T.Countable)

def tame : Subalgebra ℚ (∀ i, ((𝒴.Y i).cox cT).R) where
  carrier := {a | (a · |>.1) ∈ L.conv T}
  add_mem' := (L.conv T).add_mem
  mul_mem' := (L.conv T).mul_mem
  algebraMap_mem' x := (L.exists_lim (fun _ => height_div 0) fun i => (Algebra.algebraMap_eq_smul_one (A := ((𝒴.Y i).cox cT).R) x ▸
    (((𝒴.Y i).cox cT).sec 0).smul_mem x ((𝒴.Y i).cox cT).one_mem : algebraMap ℚ _ x ∈ ((𝒴.Y i).cox cT).sec 0)).imp fun _ => And.imp_left L.mem_germs

def product : Cox n where
  R := L.tame cT
  sec D := ⟨⟨⟨{a | ∀ i, a.1 i ∈ ((𝒴.Y i).cox cT).sec D}, fun h k i => add_mem (h i) (k i)⟩, fun _ => zero_mem _⟩, fun x _ h i => Submodule.smul_mem _ x (h i)⟩
  one_mem i := ((𝒴.Y i).cox cT).one_mem
  mul_mem h k i := ((𝒴.Y i).cox cT).mul_mem (h i) (k i)
  generates {D k δ} p d l a h := by
    choose b m e using fun i => (Submodule.mem_iSup_iff_exists_finsupp ..).1 (((𝒴.Y i).cox cT).generates p d l (h i))
    obtain rfl : ∑ j, (⟨(b · j), (L.exists_lim (fun _ => height_div _) (m · j)).imp fun _ => And.imp_left L.mem_germs⟩ : L.tame cT) = a :=
      Subtype.ext (funext fun i => by simp [← e, Finsupp.sum_fintype])
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j (m · j)

theorem exists_mem {D : Poles n} (h : ∀ i, a i ∈ (𝒴.Y i).sec T D.div) : ∃ b ∈ (L.product cT).sec D, ∀ i, (b.1 i).1 = a i :=
  ⟨⟨fun i => ⟨a i, Forms.mem_germs (h i)⟩, (L.exists_lim (fun _ => height_div _) h).imp fun _ => And.imp_left L.mem_germs⟩, h, fun _ => rfl⟩

omit [NeZero n] in
theorem div_term (t : ℚ≥0) (k : Fin n) : (ofExp (t • Exp.term q k)).div = (t : ℝ) • Divisor.term q k := by
  rw [show ofExp (t • Exp.term q k) = Pi.single 0 (Pi.single k (t * q : ℚ)) + Pi.single 1 (Pi.single k (t : ℚ)) by
    ext j i; fin_cases j <;> by_cases h : i = k <;> simp [ofExp, Exp.term, h]]
  simp only [map_add, div_single, Divisor.term, smul_add, Finsupp.smul_single]; simp [-Finsupp.single_mul]

variable [n.AtLeastTwo] [NeZero q] {G : Type} [Group G] {𝒯 : ∀ i, (𝒴.Y i).Toric G}

theorem exists_marked (pos : 0 < c) (le : L.sites ⊆ T) (sep : ∀ i, (𝒯 i).Separated (Z i) q (3 * q * c * M i)) : ∃ γ : Marked (L.product cT) q,
    (∀ t i, ((γ.ϖ t).1 i).1 = (pw (t * c * M i) : (𝒴.Y i).Pt → Bop (K i))) ∧ ∀ p t a, γ.Low p t a → ∀ i, (𝒴.Y i).Low (if Z i · = p then t * c * M i else 0) (a.1 i).1 := by
  have pM := 𝒴.scaled.pos
  choose ϖ mem e using fun t : ℚ≥0 => L.exists_mem cT (D := 0) fun i => by
    rw [map_zero]; exact Fibre.pw_mem_sections_of_nonneg (δ := t * c * M i) (by have := pM i; positivity)
  refine ⟨{
    Low p t a := ∀ i, (𝒴.Y i).Low (if Z i · = p then t * c * M i else 0) (a.1 i).1
    low_zero p h i := (low_of_height (height_div _) (h i)).mono fun _ => by simp
    low_mono h l i := (h i).mono fun _ => by have := pM i; dsimp only; split; exacts [by gcongr, le_rfl]
    low_mul h k i := ((h i).mul (k i)).mono fun _ => by dsimp; split <;> simp [add_mul]
    ϖ, ϖ_mem := mem
    ϖ_comm t a := Subtype.ext (funext fun i => Subtype.ext (show Commute ((ϖ t).1 i).1 (a.1 i).1 from e t i ▸
      (a.1 i).1.inductionOn (p := Commute _) fun f => congrArg Germ.ofFun (power_comm₂ _ f)))
    low_ϖ p t i := e t i ▸ Fibre.Low.mono (ψ := fun _ => t * c * M i) ⟨_, rfl, .of_forall fun _ => Bop.Deep.power _⟩ fun _ => by
      have := pM i; dsimp only; split; exacts [le_rfl, by positivity]
    divide {D a t} m l := ?_
    one_mem e i := ⟨1, Fibre.integral_iff.1 (((𝒴.Y i).gauss.vanishes_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 (Rat.cast_nonneg.2 (NNRat.coe_nonneg _)))).mono
      (height_div (ofExp e)).ge).integral, .one, rfl⟩
    relation {J ε} k two pε := ?_ }, e, fun _ _ _ => id⟩
  · choose f int o z using m
    obtain ⟨b, m, x⟩ := L.exists_mem cT (D := D) (a := fun i => Germ.ofFun ((fun _ => (Bop.power (K i) (t * c * M i))⁻¹.1) * f i)) fun i => by
      refine ⟨_, Fibre.integral_iff.1 (((𝒴.Y i).gauss.vanishes_iff_ae (t := 0) ((𝒴.Y i).mul_mem' ((𝒴.Y i).const_mem _) (int i).mem)).2 ?_).integral,
        .mul (fun _ => on_power_inv ..) (o i), rfl⟩
      filter_upwards [eventually_all.2 fun p => Fibre.low_coe.1 ((show Germ.ofFun (f i) = (a.1 i).1 from z i) ▸ l p i)] with y h
      exact Bop.deep_iff.1 ((Bop.Deep.power_inv _).mul (h (Z i y)) (by simp [height_div]))
    refine ⟨b, m, Subtype.ext (funext fun i => Subtype.ext ((congrArg₂ (· * ·) (e t i) (x i)).trans (.trans (congrArg Germ.ofFun ?_) (z i))))⟩
    exact funext fun _ => Units.mul_inv_cancel_left ..
  have pq := NeZero.pos q
  choose s hs peak using fun i => (sep i).exists_off cT (δ := J * ε) (by positivity) k
  choose a ha v using fun i => exists_relation (𝒯 i) two (by positivity) (by have := pM i; positivity) cT ((Set.subset_iUnion _ i).trans (L.sites_eq ▸ le))
    ((hs i true).2.1.add (hs i false).2.1) ((hs i true).1.add (hs i false).1) (peak i)
  choose σ mσ eσ using fun p => L.exists_mem cT (D := ofExp ((2 * (J * ε)) • Exp.term q k)) fun i => ⟨s i p, by rw [div_term]; exact_mod_cast (hs i p).1, (hs i p).2.1, rfl⟩
  choose b mb eb using fun m : Option (grid k J (degree n q * J)) => L.exists_mem cT (D := ofExp ((degree n q * (J * ε)) • Exp.term q k) -
      ofExp (m.elim ((2 * (J * ε)) • Exp.term q k) fun m => ∑ l, (m.1 l * ε) • Exp.term q l)) fun i => ⟨a i m, by
    have := (ha i m).1
    cases m <;> simpa only [Option.elim, map_sub, map_sum, div_term, NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_ofNat] using this, (ha i m).2, rfl⟩
  refine ⟨3 * ε / (8 * (n + 1)), by positivity, σ, (b <| some ·), b none, mb none, fun m => mb (some m), fun p => ⟨mσ p, fun i => ?_, fun i => ?_⟩⟩
  · rw [eσ]; convert (hs i p).2.2 using 3; push_cast; ring
  let π : (L.product cT).R →+* (𝒴.Y i).Germ := ((𝒴.Y i).germs T).subtype.comp ((Pi.evalRingHom _ i).comp (L.tame cT).val.toRingHom)
  refine ⟨(s i true + s i false) * a i none + ∑ m, a i (some m) - 1, show Germ.coeRingHom _ _ = π ((σ true + σ false) * b none + ∑ m, b (some m) - 1) from ?_,
    (v i).ae.mono fun y l => Bop.deep_iff.2 (l.trans (ball_le_ball ?_))⟩
  · simp only [map_sub, map_add, map_mul, map_sum, map_one, show ∀ p, π (σ p) = _ from (eσ · i), show ∀ m, π (b m) = _ from (eb · i)]; rfl
  have := pM i
  simp only [map_smul, show (𝒴.Y i).gauss.height (Divisor.term q k) = 0 by simpa using (congrArg _ (div_term 1 k).symm).trans (height_div _), smul_zero, sub_zero]
  split; exacts [le_of_eq (by push_cast; field_simp; ring), by positivity]

variable (Z) in
theorem exists_actions (pos : 0 < c) (cS : S.Countable) (le : L.sites ⊆ S) (sep : ∀ i, (𝒯 i).Separated (Z i) q (3 * q * c * M i)) :
    ∃ (A : Cox n) (γ : Marked A q) (ρ : ∀ i, γ.Action (𝒴.Y i) (Z i) S (c * M i)) (σ : γ.Action L.toFibre (L.side Z) S c), ∀ s, L.Lim (ρ · |>.eval s) (σ.eval s) := by
  have := 𝒴.countable
  choose u d using fun i => (𝒴.Y i).exists_monomials cS
  have cT := cS.union (Set.countable_iUnion fun i => (u i).countable)
  obtain ⟨γ, e, low⟩ := L.exists_marked cT pos (le.trans Set.subset_union_left) sep
  obtain ⟨φ, h⟩ := L.exists_hom S
  let ρ (i) : γ.Action (𝒴.Y i) (Z i) S (c * M i) := ⟨((𝒴.Y i).action (u i) cT ((Set.subset_iUnion _ i).trans (L.sites_eq ▸ le))
    (Set.union_subset_union_right _ (Set.subset_iUnion (u · |>.sites) i)) (d i)).comap ⟨(Pi.evalRingHom _ i).comp (L.tame cT).val.toRingHom, (· i)⟩,
    mul_pos pos (𝒴.scaled.pos i), fun a => (𝒴.Y i).germs_anti Set.subset_union_left (a.1 i).2, fun t => by rw [← mul_assoc]; exact e t i,
    fun h => by rw [← mul_assoc]; exact low _ _ _ h i⟩
  have U (D : Poles n) := L.exists_lim (fun i => by simpa using (𝒴.Y i).height_gap 0 D) fun i => (ρ i).unit_mem D
  let r : (L.product cT).R →+* L.conv S := (RingHom.pi fun i => (ρ i).res).codRestrict _ fun a => a.2.imp fun _ => And.imp_left (L.germs_anti Set.subset_union_left ·)
  let v : AddChar (Poles n) (L.conv S) := ⟨fun D => ⟨_, (U D).imp fun _ => And.imp_left L.mem_germs⟩, by ext i; simp, fun _ _ => by ext i; simp [AddChar.map_add_eq_mul]⟩
  refine ⟨_, γ, ρ, ⟨⟨le, φ.comp r, φ.toMonoidHom.compAddChar v, fun {D a} m => ?_, fun D => ?_, fun a D => (show Commute (r a) (v D) from Subtype.ext (funext fun i => (ρ i).comm a D)).map φ⟩, pos,
    fun a => (h _).1, fun t => (h _).2.unique ⟨_, _, (funext (e t)).symm, rfl, .of_forall fun _ => Goes.power 𝒴.scaled _⟩, fun {_ _ a} l => Lim.low (low _ _ _ l) (h (r a)).2⟩, fun s => ?_⟩
  · obtain ⟨g, m, l⟩ := L.exists_lim (fun _ => height_div _) fun i => (ρ i).res_mem m
    rwa [l.unique (h (r a)).2] at m
  · obtain ⟨g, m, l⟩ := U D
    rwa [l.unique (h (v D)).2] at m
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact .zero
  | add _ _ h k => simp only [map_add]; exact h.add k
  | single D a => simp only [Cox.Action.eval_single]; exact (h (r a)).2.mul (h (v D)).2

end SteinbergForms.Canonical.Sequence.Limit
