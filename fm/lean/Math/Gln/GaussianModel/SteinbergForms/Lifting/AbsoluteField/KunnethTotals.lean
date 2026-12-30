import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Kunneth

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass MeasureTheory SteinbergForms.Cycle Function Factors
open RankTwoForms (ValuedField)

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {ι κ I : Type} {U V : Set Site} {x big : ℝ}

def Factor.Stable (X : Factor n K) (P : (Fin 2 → ℕ) → K.Sub Unit) : Prop := ∀ a b, ∀ s ∈ X.Y.nets.hom a b, ∀ x y, (IntegralOperators.val (X.act a b x y s)).image (P a) ≤ P b

abbrev Factors.one (R : Factors n K κ) (c : κ) : Factors n K Unit := R.comap (fun _ => c) (injective_of_subsingleton _)

def Action.HasPart [Fintype κ] [DecidableEq κ] {A : Nets κ n} {σ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)] (ρ : Action A.degrees σ (IntegralOperators K)) {S : ι → A.Parts} {ν W}
    (Φ : Nets.Functional S ν W) (l : Filter I) (P : I → (κ → ℕ) → K.Sub Unit) (x : ℝ) : Prop := (∀ i, ρ.Stable (P i)) ∧ Action.Has Φ l (fun i => ρ.part (P i)) x

def Factors.Num [Fintype ι] [DecidableEq ι] (R : Factors n K ι) {S : ι → R.nets.Parts} {ν W} (Φ : Nets.Functional S ν W) (l : Filter I) (Z Q : I → Family K ι) (x : ℝ) :
    Prop := ∃ y z, R.action.HasPart Φ l Z y ∧ R.action.HasPart Φ l Q z ∧ x = y - z

theorem Factors.Has.part [Fintype ι] [DecidableEq ι] {R : Factors n K ι} {l : Filter I} {P} (h : R.Has l P x) : R.action.HasPart (Scheme.total R.cuts) l P x :=
  ⟨(h.stable · |>.action), h.out⟩

theorem Factors.Test.has [Fintype ι] [DecidableEq ι] {R : Factors n K κ} {l : Filter I} {w P} (h : R.Test l w U P x) (r : R.Regular l w) {u : ι → κ} (inj : Injective u)
    (all : ∀ c ∉ Set.range u, Disjoint U (R.get c).sites) {Q : I → Family K ι} (e : ∀ i d, P i d = Q i (d ∘ Prod.map u id)) : (R.comap u inj).Has l Q (x * ∏ i, w (u i)) := by
  obtain ⟨Z, h, -, rfl⟩ := h.exists_has r inj all
  rwa [← funext fun i => funext ((inj.prodMap injective_id).surjective_comp_right.forall.2 (e i))]

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {𝒰 : Ultrafilter I}
  {j : PartialFieldEmb F.const K} {M : Tuple Ω G P Unit} {g : G}

theorem Extrapolates.sum {α : Type} [Fintype α] {e : G → ℝ} {N : α → _} {N' : Tuple Ω G P Unit → G → ℝ → Prop} {x : α → ℝ} (h : ∀ i, Extrapolates F e big (N i) (x i))
    (c : α → ℝ) (k : ∀ᶠ M in wide F big, ∀ g (y : α → ℝ), (∀ i, N i M g (y i)) → N' M g (∑ i, c i * y i)) : Extrapolates F e big N' (∑ i, c i * x i) := by
  choose p U u h deg int eq using h
  obtain ⟨V, d, k⟩ := k.and (Filter.eventually_all.2 fun i => eventually_wide _ (u i) le_rfl)
  refine ⟨fun g => ∑ i, MvPolynomial.C (c i) * p i g, V, d, fun M g m => by simpa using (k M m).1 g _ fun i => h i M g ((k M m).2 i),
    fun g k => (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun i _ => (MvPolynomial.degreeOf_C_mul_le ..).trans (deg ..)), ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum, mul_left_comm (e _)]
  exact ⟨integrable_finsetSum _ fun i _ => (int i).const_mul _, by simp only [integral_finsetSum _ fun i _ => (int i).const_mul (c i), integral_const_mul, eq]⟩

theorem Extrapolates.mul {e : G → ℝ} {N N' : Tuple Ω G P Unit → G → ℝ → Prop} {c : ℝ} (h : c ≠ 0 → Extrapolates F e big N x)
    (k : ∀ᶠ M in wide F big, ∀ g y, (c ≠ 0 → N M g y) → N' M g (c * y)) : Extrapolates F e big N' (c * x) := by
  obtain rfl | z := eq_or_ne c 0
  · simpa using Extrapolates.sum (α := Empty) (N := fun _ => N) (N' := N') (x := 0) (e := e) isEmptyElim 0 (k.mono (by simp +contextual))
  simpa using Extrapolates.sum (α := Unit) (N' := N') (fun _ => h z) (fun _ => c) (k.mono fun M k g y h => by simpa using k g _ fun _ => h ())

theorem Extrapolates.mono {e : G → ℝ} {N N' : Tuple Ω G P Unit → G → ℝ → Prop} (h : Extrapolates F e big N x) (k : ∀ᶠ M in wide F big, ∀ g y, N M g y → N' M g y) :
    Extrapolates F e big N' x := one_mul x ▸ Extrapolates.mul (fun _ => h) (by simpa)

theorem Factors.Test.unique {R : Factors n K κ} {w P y} (h : R.Test (𝒰 : Filter I) w U P x) (k : R.Test (𝒰 : Filter I) w V P y) (r : R.Regular (𝒰 : Filter I) w)
    (z : ∀ c, w c ≠ 0) : x = y := by
  classical
  obtain ⟨s, a, b⟩ := (Filter.Eventually.and (h.lately r) (k.lately r)).exists
  exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun _ _ => z _) (tendsto_nhds_unique a.out.number b.out.number)

variable (Ω G P K) in
abbrev Stem := Arm Ω G P ((Fin 2 → ℕ) → K.Sub Unit)

namespace Arm
variable (s t : Stem K Ω G P)

open Classical in
theorem sup_marks {α β : Type} [SemilatticeSup β] [OrderBot β] (a : Arm Ω G P α) (φ) (f : α → β) :
    (a.marks M g φ).sup f = f a.rel ⊔ (a.pathDiagonals M g).toFinset.sup (f <| φ ·) ∧ (a.inner φ).sup f = f a.rel ⊔ (edges a.stop a.path).toFinset.sup (f <| φ ·) := by
  have e (l : List _) : (l.map φ).toFinset.sup f = l.toFinset.sup (f <| φ ·) := by induction l <;> simp [*]
  simp only [marks, inner, List.toFinset_cons, sup_insert, e, and_self]

variable (I) in
abbrev put (c : κ) : Arm Ω G P (I → Family K κ) := s.map fun X _ d => X (curry d c)

variable (j) in
structure Fits (X : Factor n K) (v : ℝ) : Prop where
  path : IsPath F v X.sites (s.stop :: s.path)
  long : max n (2 * G.m) < s.path.length
  nonempty : X.sites.Nonempty
  source (a) : On X.sites (s.source a)
  rel (a) : On (X.sites ∪ s.stop.sites) (s.rel a)
  le (a) : s.rel a ≤ s.source a ⊓ j s.stop.space

variable (j I) in
def short (c : κ) (k : ℕ) : I → Family K κ := (((s.put I c).take k).inner (steady j)).sup (((s.put I c).take k).top (steady j) ⊓ ·)

variable (j n I) in
def regularityTestFamilies : Set (I → Family K Unit) := {⊤, (s.put I ()).source} ∪ s.short I j () '' .Iic n

variable (𝒰 j) (e : G → ℝ)

abbrev One (big : ℝ) (R : Factors n K Unit) {S : Unit → R.nets.Parts} {ν W} (Φ : Nets.Functional S ν W) {N : Lin} (y : Cyc N F) (X : I → K.Sub Unit) : ℝ → Prop :=
  Extrapolates F e (max big ‖y.frame.width‖) fun M g x => R.Num Φ 𝒰 ((s.put I ()).top (steady j) ⊓ (steady j M.space ⊓ steady j y.frame.space))
    ((s.put I ()).ends M (steady j) (steady j y.frame.space) fun i _ => ((y.at' (X i)).term j).null j ((M.frame ()).translate g⁻¹)) (M.unit * (y.frame.unit * x))

abbrev Two (big : ℝ) (R : Factors n K Bool) {S : Bool → R.nets.Parts} {ν W} (Φ : Nets.Functional S ν W) : ℝ → Prop := Extrapolates F e big fun M g x =>
  R.Num Φ 𝒰 ((s.put I true).whole (t.put I false) M (steady j)) ((s.put I true).null (t.put I false) M g (steady j)) (M.unit * x)

variable {𝒰 j e s t} {R : Factors n K κ} {w : κ → ℝ} {c : κ} {v v' : ℝ}

theorem short_eq (k i d) : s.short I j c k i d = s.short I j () k i (d ∘ Prod.map (fun _ => c) id) := by
  simp only [short, (sup_marks (M := s.stop.toTuple) (g := 1) ..).2, Pi.sup_apply, Finset.sup_apply]; rfl

theorem Fits.sound [Countable I] (f : s.Fits j (R.get c) v) (r : R.Regular (𝒰 : Filter I) w) (p : R.Plain s.sites)
    (h : ∀ X ∈ s.regularityTestFamilies n I j, ∃ x, (R.one c).Has 𝒰 X x) : (s.put I c).Sound 𝒰 R w j (R.get c).sites v := by
  have reg {X V} (m : X ∈ s.regularityTestFamilies n I j) (l : V ⊆ s.sites) (o : ∀ i d, On ((R.get c).sites ∪ V) (X i d)) :
      R.Reg 𝒰 w ((R.get c).sites ∪ V) fun i d => X i (d ∘ Prod.map (fun _ => c) id) := (h X m).elim fun x h =>
    ⟨x / w c, _, injective_of_subsingleton _, by rwa [Fintype.prod_unique, div_mul_cancel_of_imp fun z => h.eq_zero (z ▸ r.has c)],
      (R.get c).countable.union ((countable_sitesOf _).mono l), fun _ => le_sup_left, fun d z => (R.disjoint fun e => z ⟨(), e⟩).union_left ((p d).mono_left l), o⟩
  refine ⟨f.path, p, (le_max_left ..).trans_lt f.long, by simpa using! reg (V := ∅) (.inl (.inr rfl)) (by simp) fun _ _ => On.inl (f.source _), fun _ _ => f.le _, fun k l => ?_⟩
  have e := List.take_append_drop (k + 1) (s.stop :: s.path)
  have q := (isPath_append.1 (e.symm ▸ f.path)).1
  refine ((funext₂ (short_eq (I := I) (j := j) (s := s) (c := c) k)).symm ▸ reg (V := (s.take k).sites) (.inr ⟨k, l, rfl⟩) (le_sup_left.trans (sitesOf_append.symm.trans (congrArg sitesOf e)).le) fun i d => ?_ :
    R.Reg 𝒰 w _ (s.short I j c k))
  have top : On ((R.get c).sites ∪ (s.take k).sites) _ := Class.inf _ (On.inl (f.source (curry d ()))) (On.inr (j.on (const_spaces q) (on_spaces _)))
  obtain ⟨M, m, z, off⟩ := F.exists_tuple (ι := Unit) (countable_sitesOf (s.stop :: s.path.take k)) (w := 1) fun _ _ => one_pos
  simp only [short, (sup_marks (M := M) (g := 1) ..).2, Pi.sup_apply, Finset.sup_apply]
  exact Class.sup _ (Class.inf _ top (On.mono (f.rel _) (Set.union_subset_union_right _ le_sup_left))) (sup_induction (Class.bot _) (fun _ a _ => Class.sup _ a) fun X x =>
    have x : X ∈ edges s.stop (s.path.take k) := by simpa using x
    Class.inf _ top (On.inr (j.on ((s.take k).const_starRelations M 1 (q.off off.symm) m (by simp [z]) X (List.mem_append_left _ x)) (on_edges x))))

variable [Countable I] [Countable κ] [IsRich Ω] (r : R.Regular (𝒰 : Filter I) w)
include r

theorem Sound.one (h : (s.put I c).Sound 𝒰 R w j (R.get c).sites v) {y : Cyc (FieldUltrapower 𝒰 K) F} {X : I → K.Sub Unit}
    (lim : ulim 𝒰 X = y.rel) (valid : ∀ i, (y.at' (X i)).Valid V) (count : V.Countable) (plain : R.Plain V) (d : Disjoint ((R.get c).sites ∪ s.sites) V)
    (f : (s.put I c).IsFlatOn 𝒰 j big y) (k : w c ≠ 0 → (∀ c, w c ≠ 0) ∧ (s.put I c).MeetsTo 𝒰 R w j e big y X x) :
    s.One 𝒰 j e big (R.one c) (Scheme.total (R.one c).cuts) y X (w c * x) := by
  refine Extrapolates.mul (k · |>.2) ?_
  filter_upwards [f, eventually_plain (R := R), eventually_wide 1 (h.countable.union (countable_sitesOf (s.stop :: s.path))), eventually_root y (valid 𝒰.neBot.nonempty.some).fits count]
    with M f p m root g u meets
  obtain ⟨⟨a, top⟩, b, rel⟩ := h.reg_ends r (E := fun _ => j y.frame.space) (fun _ => m.mem) (fun _ => m.le) p (sites_unit M ▸ m.off) count plain d
    (fun i => On.mono (Cyc.on_space y.mem) (valid i).sites) (fun i => Set.union_comm .. ▸ sites_unit M ▸ ((valid i).term (j := j)).on_null (root.translate g⁻¹))
    (by convert! f g using 2; simp [Cyc.Term.null, Cyc.Term.top, Cyc.term, lim])
  have all d (z : d ∉ Set.range fun _ : Unit => c) := ((R.disjoint fun e => z ⟨(), e⟩).union_left (h.plain d)).union_left ((p d).union_left (plain d))
  refine ⟨_, _, (top.has r _ all fun _ _ => rfl).part, (rel.has r _ all fun _ _ => ?_).part, ?_⟩
  · simp only [ends, sup_insert, (sup_marks ..).1, Pi.sup_apply, Finset.sup_apply]; rfl
  obtain z | z := eq_or_ne (w c) 0; simp [z]
  obtain ⟨_, _, _, p, q, e⟩ := meets z
  rw [mul_left_comm _ (w c), e, top.unique p r (k z).1, rel.unique q r (k z).1, Fintype.prod_unique]; field_simp [M.unit_pos.ne']

theorem Sound.two {u : Bool → κ} (inj : Injective u) (h : (s.put I (u true)).Sound 𝒰 R w j (R.get (u true)).sites v)
    (h' : (t.put I (u false)).Sound 𝒰 R w j (R.get (u false)).sites v') (d : Disjoint ((R.get (u true)).sites ∪ s.sites) ((R.get (u false)).sites ∪ t.sites))
    (f : (s.put I (u true)).IsFlat₂ 𝒰 j (t.put I (u false)))
    (k : w (u true) * w (u false) ≠ 0 → (∀ c, w c ≠ 0) ∧ PairsTo 𝒰 R w j (s.put I (u true)) (t.put I (u false)) e big x) :
    Two 𝒰 j s t e big (R.comap u inj) (Scheme.total (R.comap u inj).cuts) (w (u true) * w (u false) * x) := by
  refine Extrapolates.mul (k · |>.2) ?_
  filter_upwards [f big, eventually_plain (R := R), eventually_wide 1 (h.countable.union (countable_sitesOf (s.stop :: s.path))),
    eventually_off (h'.countable.union (countable_sitesOf (t.stop :: t.path)))] with M f p m off g y meets
  obtain ⟨⟨a, top⟩, b, rel⟩ := h.reg_null r (fun _ => m.mem) (fun _ => m.le) p (sites_unit M ▸ m.off) h' off d (f g)
  have all d (z : d ∉ Set.range u) := (((R.disjoint fun e => z ⟨true, e⟩).union_left (h.plain d)).union_left
    ((R.disjoint fun e => z ⟨false, e⟩).union_left (h'.plain d))).union_left (p d)
  refine ⟨_, _, (top.has r inj all fun _ _ => rfl).part, (rel.has r inj all fun _ _ => ?_).part, ?_⟩
  · simp only [null, both, sup_union, (sup_marks ..).1, Pi.sup_apply, Finset.sup_apply]; rfl
  rw [Fintype.prod_bool]
  obtain z | z := eq_or_ne (w (u true) * w (u false)) 0; simp [z]
  obtain ⟨_, _, _, p, q, rfl⟩ := meets z
  rw [top.unique p r (k z).1, rel.unique q r (k z).1]; field_simp [M.unit_pos.ne']

end Arm
end

open Descent
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
  {𝓜 : SteinbergForms.Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} {B : Basis 𝓜 e} {i : SitedFieldEmbedding B.K K}

set_option maxHeartbeats 600000 in
theorem Grid.total (Γ : Grid B i) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (R : Factors n K Bool) (s : Bool → ArmOnVariety 𝓜.S ((Fin 2 → ℕ) → K.Sub Unit)) {v}
    (fits : ∀ c, (s c).Fits (ground B i) (R.get c) v) (has : ∀ c, ∀ X ∈ (s c).regularityTestFamilies n ℕ (ground B i), ∃ x, (R.one c).Has B.𝒰 X x) (count : V.Countable)
    (off : ∀ c, Disjoint ((R.get c).sites ∪ (s c).sites) V) (apart : Disjoint ((R.get true).sites ∪ (s true).sites) ((R.get false).sites ∪ (s false).sites))
    {y : Fin B.r → Terms B i V} (basis : ∀ c, (y c).toCyc = (B.y c).map (.uprod B.𝒰 fun _ => i)) 
    (flat : ∀ {κ} c (d : κ), ((s c).put ℕ d).IsFlat B.𝒰 (ground B i)) {α : Type} (y' : α → Terms B i V)
    (flat₁ : ∀ {κ} c (d : κ) k, (Sum.elim y y' k).IsFlat ((s c).put ℕ d) v)
    (flat₂ : ∀ {κ} (c d : κ), ((s true).put ℕ c).IsFlat₂ B.𝒰 (ground B i) ((s false).put ℕ d)) : ∃ z : Bool → Fin B.r → ℝ,
      (∀ c k, (s c).One B.𝒰 (ground B i) e (threshold 𝓜.S v (s c).path.length (y k).size) (R.one c) (Scheme.total (R.one c).cuts) (y k).toCyc (y k).term (z c k)) ∧
      (∀ c k, (s c).One B.𝒰 (ground B i) e (threshold 𝓜.S v (s c).path.length (y' k).size) (R.one c) (Scheme.total (R.one c).cuts) (y' k).toCyc (y' k).term
        (∑ a, ∑ b, z c a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) e (y' k).toCyc (y b).toCyc)) ∧
      Arm.Two B.𝒰 (ground B i) (s true) (s false) e (threshold₂ 𝓜.S v (s true).path.length (s false).path.length)
        R (Scheme.total R.cuts) (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) := by
  classical
  choose w top using fun c => has c ⊤ (.inl (.inl rfl))
  have r : R.Regular (B.𝒰 : Filter ℕ) w := ⟨(fits · |>.nonempty), top⟩
  have plain c : R.Plain (s c).sites := fun d => by
    cases c <;> cases d
    exacts [(fits _).path.disjoint.symm, apart.symm.mono le_sup_right le_sup_left, apart.mono le_sup_right le_sup_left, (fits _).path.disjoint.symm]
  have pl : R.Plain V := fun c => (off c).symm.mono_right le_sup_left
  have sound c := (fits c).sound r (plain c) (has c)
  have r' : (R.comap (Subtype.val : {c // w c ≠ 0} → _) Subtype.val_injective).Regular (B.𝒰 : Filter ℕ) (w ·) := ⟨(r.1 ·), (r.2 ·)⟩
  have sound' (c : {c // w c ≠ 0}) := Arm.Fits.sound (c := c) (fits c) r' (plain c ·) (has c)
  obtain ⟨z, first, one, two⟩ := Γ.kunneth int symm r' (fun c => ((top c).mem_Icc (top c)).1.lt_of_ne' c.2) count (pl ·) basis
    (fun c : {c // w c ≠ 0} => ⟨(s c).put ℕ c, _, sound' c, flat .., (le_max_right ..).trans_lt (fits c).long⟩) (off ·) fun c k => flat₁ _ _ (.inl k)
  obtain ⟨u, eq⟩ : ∃ u : Bool → Fin B.r → ℝ, ∀ c, z c = u c := ⟨fun c => if h : w c ≠ 0 then z ⟨c, h⟩ else 0, fun c => by simp [c.2]⟩
  simp only [eq] at first one two
  have key c k {x} (h : ∀ z : w c ≠ 0, ((s c).put ℕ (⟨c, z⟩ : {c // w c ≠ 0})).MeetsTo B.𝒰 (R.comap _ Subtype.val_injective) (w ·) (ground B i) e
      (threshold 𝓜.S v (s c).path.length (Sum.elim y y' k).size) (Sum.elim y y' k).toCyc (Sum.elim y y' k).term x) := if z : w c = 0 then
    (sound c).one (x := x) (e := e) r (Sum.elim y y' k).ultralimitTermEq (Terms.valid _) count pl (off c) (flat₁ c _ k) (absurd z) else
      (sound' ⟨c, z⟩).one r' (Sum.elim y y' k).ultralimitTermEq (Terms.valid _) count (pl ·) (off c) (flat₁ c _ k) fun _ => ⟨(·.2), h z⟩
  refine ⟨fun c k => w c * u c k, fun c k => key c (.inl k) (first ⟨c, ·⟩ k), fun c k => ?_, ?_⟩
  · simpa only [Finset.mul_sum, mul_assoc] using! key c (.inr k)
      (x := ∑ a, ∑ b, u c a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 K).compPartialFieldEmb (ground B i)) e (y' k).toCyc (y b).toCyc) fun z => one ⟨c, z⟩ _ (flat₁ c _ (.inr k))
  rw [show ∑ a, ∑ b, w true * u true a * B.matrix⁻¹ a b * (w false * u false b) = w true * w false * ∑ a, ∑ b, u true a * B.matrix⁻¹ a b * u false b by
    simp only [Finset.mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  obtain z | z := eq_or_ne (w true * w false) 0
  · exact Arm.Sound.two r injective_id (sound true) (sound false) apart (flat₂ _ _) (absurd z)
  replace z := (Bool.forall_bool (p := (w · ≠ 0))).2 (mul_ne_zero_iff.1 z).symm
  exact Arm.Sound.two r' (u := fun c => ⟨c, z c⟩) (fun _ _ => congrArg Subtype.val) (sound' ⟨true, z _⟩) (sound' ⟨false, z _⟩) apart (flat₂ _ _) fun _ =>
    ⟨(·.2), two ⟨true, z _⟩ ⟨false, z _⟩ apart (flat₂ _ _)⟩

end SteinbergForms.Lifting.Field
