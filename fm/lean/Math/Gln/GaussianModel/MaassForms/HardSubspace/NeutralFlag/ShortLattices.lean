import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.LocalModules

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology Matrix GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Given Φ T v D}

theorem shift_short (e : ℝ) : pi A s e ∈ shorts A s := Subring.subset_closure ⟨1, e, by simp [shift]⟩
theorem single_short (i j : s) : term (single i j 1) 1 0 ∈ shorts A s := Subring.subset_closure ⟨single i j 1, 0, by congr 1; ext; simp [single_apply]⟩

structure IsShort (X : Place Φ T → AddSubgroup (Univ (Entry A s))) : Prop where
  df : Def (Place.order) (shorts A s) fun ω => box fun _ : Unit => X ω
  thick (ω : Place Φ T) : ∀ᶠ e in atTop, mulBy (pi A s e) ω.order.unit ≤ X ω

theorem IsShort.stable {X : Place Φ T → AddSubgroup (Univ (Entry A s))} (h : IsShort X) (ω : Place Φ T) (a e) (k : Φ.Small ω.w a (e / ω.ε)) :
    mulBy (term (scalar s a) 1 e : Entry A s) (X ω) ≤ X ω := by
  have m : term (scalar s a) 1 e ∈ ω.order.O := Subring.subset_closure (.inl ⟨a, e, k, rfl⟩)
  have c : shorts A s ≤ Subring.centralizer {term (scalar s a) 1 e} := Subring.closure_le.2 <| by
    rintro _ ⟨g, f, rfl⟩ _ rfl
    rw [term_mul, term_mul, add_comm]; congr 1; ext; simp [Int.cast_comm]
  generalize (term (scalar s a) 1 e : Entry A s) = z at *
  have c {ι κ : Type} [Fintype κ] {p : Matrix ι κ (Entry A s)} (hp : ∀ i j, p i j ∈ shorts A s) (x : κ → Univ (Entry A s)) : act p (z • x) = z • act p x := by
    ext i; simp [act_apply, Finset.smul_sum, smul_smul, c (hp i _) z rfl]
  obtain ⟨μ, κ, _, _, p, t, hp, ht, h⟩ := h.df
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, h1, h2, h3⟩ := mem_cut.1 ((h ω).2.le (mem_box.2 fun _ => hx))
  exact mem_box.1 ((h ω).2.ge ((mem_cut (y := fun _ => z • x)).2 ⟨z • y, fun k => ω.order.smul_mem m (h1 k), by simp [c ht, h2], by rw [c hp, h3]; rfl⟩)) ()

theorem IsShort.tw {X : Place Φ T → AddSubgroup (Univ (Entry A s))} (h : IsShort X) (c : ℝ) : IsShort fun ω => mulBy (pi A s c) (X ω) where
  df := by simpa only [box_mulBy] using h.df.map (f := pi A s c • 1) (by simp [shift_short])
  thick ω := ((tendsto_atTop_add_const_left _ (-c) tendsto_id).eventually (h.thick ω)).mono fun e h => by
    simpa [← shift_add] using mulBy_mono (pi A s c) h

def Lat (_ : Given Φ T v D) : Type := {X : Place Φ T → AddSubgroup (Univ (Entry A s)) // IsShort X}

instance : Lattice (Lat G) :=
  Subtype.lattice
    (fun X Y h h' => ⟨by simpa only [Pi.sup_apply, box_sup] using h.df.sup h'.df, fun ω => (h.thick ω).mono fun _ => le_sup_of_le_left⟩)
    fun X Y h h' => ⟨by
      simpa only [Pi.inf_apply, box_inf] using h.df.inf h'.df fun ω =>
        let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (h'.thick ω)).exists
        ⟨_, ⟨e, h0, rfl⟩, fun y hy => mem_box.2 fun k => l ⟨_, hy k, rfl⟩⟩,
      fun ω => ((h.thick ω).and (h'.thick ω)).mono fun _ => le_inf_iff.2⟩

namespace Lat

def on (X : Lat G) (ω : Place Φ T) : AddSubgroup (Univ (Entry A s)) := X.1 ω
theorem is (X : Lat G) : IsShort X.on := X.2
theorem ext {X Y : Lat G} (h : ∀ ω, X.on ω = Y.on ω) : X = Y := Subtype.ext (funext h)
theorem le_def {X Y : Lat G} : X ≤ Y ↔ ∀ ω, X.on ω ≤ Y.on ω := .rfl
@[simp] theorem on_sup (X Y : Lat G) (ω) : (X ⊔ Y).on ω = X.on ω ⊔ Y.on ω := rfl
@[simp] theorem on_inf (X Y : Lat G) (ω) : (X ⊓ Y).on ω = X.on ω ⊓ Y.on ω := rfl

abbrev sum (X : κ → Lat G) (ω : Place Φ T) := box fun k => (X k).on ω

theorem def_sum (X : κ → Lat G) : Def (Place.order) (shorts A s) (sum X) := by
  classical
  convert Def.finsetSup .univ fun k => (X k).is.df.map (f := incl (Entry A s) k) fun i _ => Def.one_mem i k with ω
  exact eq_of_forall_ge_iff fun Y => by simp [box_le (Λ := Entry A s) (Y := Y)]

theorem isLat (X : κ → Lat G) (ω : Place Φ T) : ω.order.IsLat (sum X ω) :=
  let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k => (X k).is.thick ω)).exists
  ⟨(def_sum X).one ω, _, ⟨e, h0, rfl⟩, fun _ hy => mem_box.2 fun k => l k ⟨_, hy k, rfl⟩⟩

def twist (c : ℝ) (X : Lat G) : Lat G := ⟨_, X.is.tw c⟩
theorem on_twist (c : ℝ) (X : Lat G) (ω) : (twist c X).on ω = mulBy (pi A s c) (X.on ω) := rfl

instance : Building (Lat G) where
  vl X := (Model.base G).measure.vol (sum (fun _ : Unit => X) (Model.base G).spot)
  tw := twist
  volume_mono₂ h := Measure.vol_mono _ (isLat ..) (isLat ..) fun _ hx => mem_box.2 fun k => h _ (mem_box.1 hx k)
  volume_modular X Y := by simpa only [sum, on_sup, on_inf, box_sup, box_inf] using Measure.vol_modular _ (isLat ..) (isLat ..)
  volume_twist₂ a X := by
    have := (isLat (fun _ : Unit => twist a X) (Model.base G).spot).thick
    simp only [sum, on_twist, box_mulBy] at this ⊢
    rw [Model.vol_shift _ (isLat ..) a this]; simp
  tw_zero X := ext (by simp [on_twist])
  tw_tw a b X := ext (by simp [on_twist, shift_add])
  tw_mono {a b X Y} h l := le_def.2 fun ω => by
    simpa [on_twist, shift] using mulBy_mono (pi A s b)
      ((X.is.stable ω 1 (a - b) (small_one (div_nonneg (sub_nonneg.2 h) ω.pos.le))).trans (le_def.1 l ω))

@[simp] theorem on_tw (c : ℝ) (X : Lat G) (ω) : (tw c X).on ω = mulBy (pi A s c) (X.on ω) := rfl

theorem mem_tw {c : ℝ} {X : Lat G} {ω x} : x ∈ (tw c X).on ω ↔ pi A s (-c) • x ∈ X.on ω :=
  mem_mulBy.trans ⟨by rintro ⟨x, h, rfl⟩; simpa [smul_smul, ← shift_add] using h, fun h => ⟨_, h, by simp [smul_smul, ← shift_add]⟩⟩

theorem vol_one (ω : Model G) (X : Lat G) : ω.measure.vol (sum (fun _ : Unit => X) ω.spot) = vl X :=
  ω.vol_short (def_sum _) fun ω => (isLat _ ω).thick

theorem vol_sum (ω : Model G) {X Y : κ → Lat G} (h : Y ≤ X) :
    ω.measure.vol (sum X ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k, (vl (X k) - vl (Y k)) := by
  classical
  suffices ∀ t : Finset κ, ω.measure.vol (sum (t.piecewise X Y) ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k ∈ t, (vl (X k) - vl (Y k)) by
    simpa using this .univ
  intro t; induction t using Finset.induction with
  | empty => simp
  | insert k t hk ih =>
    have e := ω.measure.vol_exact (isLat (fun _ => X k) _) (isLat (t.piecewise X Y) _) (incl _ k)
    rw [comap_incl, ← box_inf] at e
    simp only [t.piecewise_eq_of_notMem _ _ hk, inf_eq_right.2 (le_def.1 (h k) ω.spot)] at e
    rw [vol_one, vol_one] at e
    have : sum ((insert k t).piecewise X Y) ω.spot = (sum (fun _ => X k) ω.spot).map (act (incl (Entry A s) k)) ⊔ sum (t.piecewise X Y) ω.spot := by
      refine eq_of_forall_ge_iff fun Z => ?_
      have l := AddSubgroup.map_mono (f := act (incl (Entry A s) k)) (show sum (fun _ => Y k) ω.spot ≤ sum (fun _ => X k) ω.spot from
        fun _ hx => mem_box.2 fun i => h k _ (mem_box.1 hx i))
      rw [sup_le_iff, box_le (Λ := Entry A s), box_le (Λ := Entry A s)]
      refine ⟨fun g => ⟨by simpa using g k, fun i => ?_⟩, fun g i => ?_⟩ <;> obtain rfl | n := eq_or_ne i k
      · simpa [hk] using l.trans (by simpa using g i)
      · simpa [n] using g i
      · simpa using g.1
      · simpa [n] using g.2 i
    rw [this, Finset.sum_insert hk]; linarith [e (isLat ..).thick]

variable (G) in
def unit : Lat G := ⟨fun ω => ω.order.unit, by
  convert Def.span (o := Place.order (Φ := Φ) (T := T)) (S := shorts A s) (Def.one_mem (ι := Unit)); ext; simp [mem_span],
  fun ω => (eventually_ge_atTop 0).mono fun e h => by rintro _ ⟨x, hx, rfl⟩; exact ω.order.smul_mem (ω.orders.shift h) hx⟩

@[simp] theorem on_unit (ω) : (unit G).on ω = ω.order.unit := rfl

theorem exists_lat {ω : Place Φ T} {Z} (h : Def (fun _ : Unit => ω.order) (shorts A s) fun _ => Z) (th : ω.order.Thick Z) :
    ∃ X : Lat G, sum (fun _ : Unit => X) ω = Z := by
  obtain ⟨μ, κ, _, _, p, t, hp, ht, h⟩ := h
  obtain ⟨k, rfl⟩ := h ()
  have o (ω' : Place Φ T) := open_rows.1 (ω'.open_iff.2 (ω.open_iff.1 (open_rows.2 ⟨th, k⟩)))
  have (Z : AddSubgroup (Unit → Univ (Entry A s))) : ∃ X, (box fun _ : Unit => X) = Z :=
    ⟨Z.comap (Pi.constAddMonoidHom Unit _), AddSubgroup.ext fun _ => mem_box.trans Unique.forall_iff⟩
  choose X e using fun ω : Place Φ T => this (ω.order.cut p t)
  suffices i : IsShort X from ⟨⟨X, i⟩, e ω⟩
  refine ⟨⟨μ, κ, inferInstance, inferInstance, p, t, hp, ht, fun ω => ⟨(o ω).2, e ω⟩⟩, fun ω => ?_⟩
  obtain ⟨_, ⟨a, -, rfl⟩, h⟩ := (o ω).1
  filter_upwards [eventually_ge_atTop a] with b l
  rintro _ ⟨x, hx, rfl⟩
  have := h (pi A s (b - a) • fun _ => x) fun _ => ω.order.smul_mem (ω.orders.shift (sub_nonneg.2 l)) hx
  rw [smul_smul, ← shift_add, add_sub_cancel, ← e] at this; exact mem_box.1 this ()

def Fixed (X : Lat G) : Prop := ∀ ω i j, mulBy (term (single i j 1) 1 0 : Entry A s) (X.on ω) ≤ X.on ω

variable {X Y : Lat G}

theorem Fixed.sup (h : Fixed X) (h' : Fixed Y) : Fixed (X ⊔ Y) := fun ω i j => (mulBy_sup ..).le.trans (sup_le_sup (h ω i j) (h' ω i j))
theorem Fixed.inf (h : Fixed X) (h' : Fixed Y) : Fixed (X ⊓ Y) := fun ω i j => (mulBy_inf ..).trans (inf_le_inf (h ω i j) (h' ω i j))
theorem Fixed.tw (c : ℝ) (h : Fixed X) : Fixed (tw c X) := fun ω i j => by simpa [shift] using mulBy_mono (pi A s c) (h ω i j)

theorem term_eq_sum (a : Matrix s s A) (e : ℝ) : (term a 1 e : Entry A s) = ∑ i, ∑ j, term (single i j 1) 1 0 * term (scalar s (a i j)) 1 e := by
  conv_lhs => rw [matrix_eq_sum_single a]
  simp only [term_mul, mul_one, zero_add]
  simp only [term, ← MonoidAlgebra.singleAddHom_apply, map_sum]
  congr! 3; ext; simp [single_apply]

theorem Fixed.smul_mem (h : Fixed X) {ω : Place Φ T} {a : Matrix s s A} {e} (k : ∀ i j, Φ.Small ω.w (a i j) (e / ω.ε)) {x} (hx : x ∈ X.on ω) :
    (term a 1 e : Entry A s) • x ∈ X.on ω := by
  rw [term_eq_sum]; simp only [Finset.sum_smul, mul_smul]
  exact sum_mem fun i _ => sum_mem fun j _ => h ω i j ⟨_, X.is.stable ω _ e (k i j) ⟨x, hx, rfl⟩, rfl⟩

theorem exists_hull (X : Lat G) : ∃ H, Fixed H ∧ X ≤ H ∧
    ∀ ω Z, (∀ i j, mulBy (term (single i j 1) 1 0 : Entry A s) (X.on ω) ≤ Z) → H.on ω ≤ Z := by
  let H ω := Finset.univ.sup fun p : s × s => mulBy (term (single p.1 p.2 1) 1 0 : Entry A s) (X.on ω)
  have e ω Z : H ω ≤ Z ↔ ∀ i j, mulBy (term (single i j 1) 1 0 : Entry A s) (X.on ω) ≤ Z := by simp [H]
  have l ω : X.on ω ≤ H ω := fun x hx => by
    rw [← one_smul (Entry A s) x, ← term_one, ← sum_single_one, term, ← MonoidAlgebra.singleAddHom_apply, map_sum, Finset.sum_smul]
    exact sum_mem fun i _ => (e ω _).1 le_rfl i i ⟨x, hx, rfl⟩
  refine ⟨⟨H, ?_, fun ω => (X.is.thick ω).mono fun _ h => h.trans (l ω)⟩, fun ω i j => ?_, l, fun ω Z => (e ω Z).2⟩
  · convert Def.finsetSup .univ fun p : s × s => X.is.df.map (f := (term (single p.1 p.2 1) 1 0 : Entry A s) • (1 : Matrix Unit Unit (Entry A s))) (by simp [single_short]) with ω
    simp only [← box_mulBy]
    exact Finset.apply_sup_eq_sup_comp (fun Z => box fun _ : Unit => Z) (fun _ _ => box_sup ..) (by ext; simp [funext_iff])
  refine AddSubgroup.map_le_iff_le_comap.2 ((e ω _).2 fun k m => AddSubgroup.map_le_iff_le_comap.1 ((mulBy_mulBy ..).trans_le ?_))
  change _ ≤ H ω
  obtain rfl | n := eq_or_ne j k
  · simpa using (e ω _).1 le_rfl i m
  · rintro _ ⟨x, -, rfl⟩; simp [n, term]

end Lat
end Maass.HardSubspace₂.View
