import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Colength
import Gln.Reciprocity.FontaineMazur.GrowingRank.LatticeChainFiltration

noncomputable section

open Filter hiding map_sup map_inf map_top map_bot
open Topology NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format

namespace FontaineMazurTheory.DeRham.Jet.Filled

variable {α : Type} [Fintype α] {Λ : DepthSpace} {G : Ground Λ} {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ}
  {V : FieldDepths P F} (Φ : Formats G V) {𝔭 : HeightOneSpectrum (𝓞 F)} {R d t t' : ℝ} {s s' : Set α} {a : α}
  {L L' : ∀ h, Submodule (𝓞 F) (Slots α R h → 𝓞 F)}

variable (𝔭) in
def cell (R d : ℝ) (s : Set α) (t h : ℝ) : Submodule (𝓞 F) (Slots α R h → 𝓞 F) :=
  reduce 𝔭 ⌊d * h⌋₊ (.pi {i | i.1 ∉ s ∨ (i.2 : ℕ) < ⌊t * h⌋₊} fun _ => ⊥)

omit [NumberField F] in
theorem mem_reduce_pi {ι : Type} [Fintype ι] {s : Set ι} {n : ℕ} {x : ι → 𝓞 F} :
    x ∈ reduce 𝔭 n (.pi s fun _ => ⊥) ↔ ∀ i ∈ s, x i ∈ 𝔭.asIdeal ^ n := by
  classical
  constructor
  · intro h i hi
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    rw [Pi.add_apply, RingOfIntegers.coe_eq_zero_iff.1 (show algebraMap (𝓞 F) F (u i) = 0 from hu i hi), zero_add]
    exact mem_smul_top.1 hv i
  refine fun h => Submodule.mem_sup.2 ⟨x - s.indicator x, fun i hi => ?_, s.indicator x, mem_smul_top.2 fun i => ?_, sub_add_cancel ..⟩
  · change algebraMap (𝓞 F) F (x i - s.indicator x i) = 0
    rw [Set.indicator_of_mem hi, sub_self, map_zero]
  · by_cases hi : i ∈ s <;> simp [hi, h]

omit [NumberField F] in
theorem mem_cell {h : ℝ} {x} : x ∈ cell 𝔭 R d s t h ↔ ∀ i : Slots α R h, i.1 ∉ s ∨ i.2 < ⌊t * h⌋₊ → x i ∈ 𝔭.asIdeal ^ ⌊d * h⌋₊ :=
  mem_reduce_pi

omit [NumberField F] [Fintype α] in
theorem within_cell : Within 𝔭 d (cell 𝔭 R d s t) := .of_forall fun _ => above_reduce

variable (L a) in
def Holds : Prop := ∀ h x, (∀ i : Slots α R h, i.1 ≠ a → x i = 0) → x ∈ L h

omit [NumberField F] [Fintype α] in
theorem Holds.cell_le (holds : Holds a L) (hL : Within 𝔭 d L) : ∀ᶠ h in atTop, cell 𝔭 R d {a} t h ≤ L h :=
  Eventually.mono hL fun h => sup_le fun x hx => holds h x fun i ne =>
    RingOfIntegers.coe_eq_zero_iff.1 (show algebraMap (𝓞 F) F (x i) = 0 from hx i (.inl ne))

variable [Nonempty α] (hd : 0 < d • V 𝔭) (y : α → RealFiltration G.Sub)

theorem reduce_coord (s : Set α) (t : ℝ) : G.reduce hd (coord Φ R s t) = Φ.red (fun _ => default) (cell 𝔭 R d s t) hd :=
  Φ.reduce_sub _ hd (.pi _)

theorem coord_le (sub : s ⊆ s') (le : ∀ᶠ h in atTop, ⌊t' * h⌋₊ ≤ ⌊t * h⌋₊) : coord Φ R s t ≤ coord Φ R s' t' :=
  Φ.sub_mono _ (.pi _) (.pi _) (le.mono fun _ le _ hx i hi => hx i (Or.imp (mt (@sub _)) (·.trans_le le) hi))

theorem reduce_sections (a : α) : G.reduce hd (Transfer.sections (coord Φ R {a}) (y a)) =
    stairs (y a) fun b => Φ.red (fun _ => default) (cell 𝔭 R d {a} (-b)) hd := by
  simp only [← reduce_coord]
  exact reduce_along hd _ fun _ _ le => coord_le Φ subset_rfl ((eventually_ge_atTop 0).mono fun _ _ => by gcongr)

theorem reduce_marked : G.reduce hd (marked (coord Φ R) y) =
    ⨆ a, stairs (y a) fun b => Φ.red (fun _ => default) (cell 𝔭 R d {a} (-b)) hd := by
  simp only [← reduce_sections, marked, ← Finset.sup_univ_eq_iSup]
  have le {a} {s : Set α} (mem : a ∈ s) : Transfer.sections (coord Φ R {a}) (y a) ≤ G.tensor.left (coord Φ R s 0) :=
    iSup_le fun b => inf_le_of_left_le (G.tensor.left_mono (coord_le Φ (by simpa) (by simp)))
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact Bundle.reduce_bot hd
  | cons a s new ih =>
    rw [Finset.sup_cons, Finset.sup_cons, ← ih]
    have apart : G.reduce hd (coord Φ R {a} 0) ⊓ G.reduce hd (coord Φ R (s : Set α) 0) = ⊥ := by
      rw [reduce_coord, reduce_coord, ← Φ.red_inf _ hd within_cell within_cell, eq_bot_iff, ← Bundle.reduce_bot hd,
        ← Φ.sub_bot (α := Slots α R) fun _ => default, Φ.reduce_sub _ hd .bot]
      refine Φ.red_mono _ hd (within_cell.inf within_cell) (.of_forall fun h x hx => above_reduce (mem_smul_top.2 fun i => ?_))
      by_cases c : i.1 = a
      exacts [mem_cell.1 hx.2 i (.inl (c ▸ new)), mem_cell.1 hx.1 i (.inl c)]
    have zero := inf_le_inf (Bundle.reduce_mono hd (le (Set.mem_singleton a)))
      (Bundle.reduce_mono hd (Finset.sup_le (s := s) fun b mem => le (s := s) mem))
    rw [Tensor.reduce_left, Tensor.reduce_left, ← map_inf, apart, map_bot] at zero
    exact Bundle.reduce_sup hd ((contact_eq_zero_iff_inf hd.le).2
      ((Bundle.Sub.le_red_inf_red ..).antisymm ((Bundle.Red.le_def.1 zero).trans (Bundle.Sub.le_red ..))))

def filled (L : ∀ h, Submodule (𝓞 F) (Slots α R h → 𝓞 F)) : G.Red hd :=
  G.reduce hd (marked (coord Φ R) y) ⊔ G.tensor.redLeft hd (Φ.red (fun _ => default) L hd)

theorem coker_eq (hL : Within 𝔭 d L) : coker (Φ.lat (fun _ => default) 𝔭 L) (marked (coord Φ R) y) = -val (filled Φ hd y L).lat := by
  rw [filled, Bundle.Red.lat_sup, Bundle.lat_reduce, Bundle.Sub.red, Bundle.Sub.cut_sup, sup_eq_right.2 (Bundle.Red.ge _),
    Tensor.lat_redLeft, Φ.lat_red _ hd hL, coker]

theorem Holds.stairs_le (holds : Holds a L) (hL : Within 𝔭 d L) :
    (stairs (y a) fun b => Φ.red (fun _ => default) (cell 𝔭 R d {a} (-b)) hd) ≤ G.tensor.redLeft hd (Φ.red (fun _ => default) L hd) :=
  (stairs_mono _ fun _ => Φ.red_mono _ hd within_cell (holds.cell_le hL)).trans (stairs_const ..).le

theorem filled_eq (hL : Within 𝔭 d L) {K : Type} [Nonempty K] (e : K → α) (rest : ∀ a ∉ Set.range e, Holds a L) :
    filled Φ hd y L = ⨆ k, stairs (y (e k)) fun b => Φ.red (fun _ => default) (cell 𝔭 R d {e k} (-b) ⊔ L) hd := by
  simp only [Φ.red_sup _ hd within_cell hL, stairs_sup, stairs_const, ← iSup_sup, filled, reduce_marked]
  refine le_antisymm (sup_le (iSup_le fun a => ?_) le_sup_right) 
    (sup_le (iSup_le fun k => le_sup_of_le_left (le_iSup_of_le (e k) le_rfl)) le_sup_right)
  by_cases c : a ∈ Set.range e
  · obtain ⟨k, rfl⟩ := c
    exact le_sup_of_le_left (le_iSup_of_le k le_rfl)
  · exact le_sup_of_le_right ((rest a c).stairs_le Φ hd y hL)

theorem filled_top : filled Φ hd y (R := R) ⊤ = ⊤ := by rw [filled, Φ.red_top, map_top, sup_top_eq]

theorem filled_inf (hL : Within 𝔭 d L) (hL' : Within 𝔭 d L') (split : ∀ a, Holds a L ∨ Holds a L') :
    filled Φ hd y (L ⊓ L') = filled Φ hd y L ⊓ filled Φ hd y L' ∧ filled Φ hd y L ⊔ filled Φ hd y L' = ⊤ := by
  classical
  constructor
  · rw [filled, Φ.red_inf _ hd hL hL', map_inf]
    refine (distributes_iff.2 (le_antisymm (inf_le_of_left_le ?_) le_inf_sup)).sup_inf
    rw [reduce_marked]
    exact iSup_le fun a => (split a).elim (fun h => le_sup_of_le_left (le_inf (le_iSup_of_le a le_rfl) (h.stairs_le Φ hd y hL)))
      fun h => le_sup_of_le_right (le_inf (le_iSup_of_le a le_rfl) (h.stairs_le Φ hd y hL'))
  have top : L ⊔ L' = ⊤ := funext fun h => Submodule.eq_top_iff'.2 fun x => Finset.univ_sum_single x ▸ sum_mem fun i _ =>
    have off (j : Slots α R h) (ne : j.1 ≠ i.1) := Pi.single_eq_of_ne (M := fun _ => 𝓞 F) (ne_of_apply_ne Prod.fst ne) (x i)
    (split i.1).elim (fun c => Submodule.mem_sup_left (c h _ off)) fun c => Submodule.mem_sup_right (c h _ off)
  rw [filled, filled, ← sup_sup_distrib_left, ← map_sup, ← Φ.red_sup _ hd hL hL', top]
  exact filled_top Φ hd y

theorem filled_iInf {B : Type} [Fintype B] (π : α → B) {D : B → ∀ h, Submodule (𝓞 F) (Slots α R h → 𝓞 F)} (hD : ∀ b, Within 𝔭 d (D b))
    (holds : ∀ a b, π a ≠ b → Holds a (D b)) : Within 𝔭 d (⨅ b, D b) ∧ filled Φ hd y (⨅ b, D b) = ⨅ b, filled Φ hd y (D b) ∧
      val (filled Φ hd y (⨅ b, D b)).lat = ∑ b, val (filled Φ hd y (D b)).lat := by
  simp only [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset B) using Finset.cons_induction with
  | empty => exact ⟨.of_forall fun _ => le_top, by simp [filled_top]⟩
  | cons b s new ih =>
    obtain ⟨inf, sup⟩ := filled_inf Φ hd y (hD b) ih.1 fun a => (ne_or_eq (π a) b).imp (holds a b) fun eq h x hx => by
      rw [Finset.inf_apply, Submodule.mem_finsetInf]
      exact fun c mem => holds a c (by rintro rfl; exact new (eq ▸ mem)) h x hx
    rw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons, inf, ← ih.2.1, ← ih.2.2, ← ValuedLattice.val_sup_add_val_inf,
      ← Bundle.Red.lat_sup, sup]
    exact ⟨(hD b).inf ih.1, rfl, by simp⟩

end FontaineMazurTheory.DeRham.Jet.Filled
