import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Poles

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory Label

structure PartialHom (R R' : Type) [OpField R] [OpField R'] extends R →+ R' where
  dom : ℕ → AddSubgroup R
  closed (n) : IsClosed (dom n : Set R)
  one_mem (n) : 1 ∈ dom n
  mul_mem {m n x y} : x ∈ dom m → y ∈ dom n → x * y ∈ dom (m + n)
  copy_mem (g : Sym) {n x} : x ∈ dom n → g • x ∈ dom n
  map_one' : toAddMonoidHom 1 = 1
  map_mul' {m n x y} : x ∈ dom m → y ∈ dom n → toAddMonoidHom (x * y) = toAddMonoidHom x * toAddMonoidHom y
  map_smul' (g : Sym) {n x} : x ∈ dom n → toAddMonoidHom (g • x) = g • toAddMonoidHom x
  small (n) : ∀ ε > 0, ∃ δ > 0, ∀ e ∈ dom n, e * e = e → ‖e‖ < δ → ‖toAddMonoidHom e‖ < ε

variable {R R' R₀ F : Type} [OpField R] [OpField R'] [OpField R₀] [OpField F] {T U γ : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  [MulAction Sym γ] {z : γ} {a b : Frame} {g : Sym} {φ : PartialHom R R'}
set_option linter.unusedSectionVars false

namespace PartialHom
variable (φ) {x y : R} {m n : ℕ}

instance : CoeFun (PartialHom R R') fun _ => R → R' := ⟨fun φ => φ.toAddMonoidHom⟩

attribute [simp] map_one'
protected theorem map_mul (h : x ∈ φ.dom m) (k : y ∈ φ.dom n) : φ (x * y) = φ x * φ y := φ.map_mul' h k
protected theorem map_smul (g : Sym) (h : x ∈ φ.dom n) : φ (g • x) = g • φ x := φ.map_smul' g h
theorem mono (h : x ∈ φ.dom m) (l : m ≤ n) : x ∈ φ.dom n := by simpa [l] using φ.mul_mem h (φ.one_mem (n - m))
theorem apart (h : x ∈ φ.dom n) (k : x ⫫ z) : φ x ⫫ z := k.of fun g e => by rw [← φ.map_smul g h, e]

def ring : Subring R where
  carrier := {x | ∃ n, x ∈ φ.dom n}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, φ.one_mem _⟩
  add_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, add_mem (φ.mono h (by omega)) (φ.mono k (by omega))⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, φ.mul_mem h k⟩
  neg_mem' := fun ⟨n, h⟩ => ⟨n, neg_mem h⟩

theorem mem_ring : x ∈ φ.ring ↔ ∃ n, x ∈ φ.dom n := .rfl
def hom : φ.ring →+* R' := .mk' ⟨⟨fun x => φ x.1, φ.map_one'⟩, fun ⟨_, _, h⟩ ⟨_, _, k⟩ => φ.map_mul h k⟩ (by simp)
@[simp] theorem hom_apply (x) : φ.hom x = φ x.1 := rfl

def Contracts : Prop := ∀ ⦃n x⦄, x ∈ φ.dom n → ‖φ x‖ ≤ ‖x‖

def comp (ι : R₀ →ₒ R) : PartialHom R₀ R' where
  toAddMonoidHom := φ.toAddMonoidHom.comp (ι : R₀ →+ R)
  dom n := (φ.dom n).comap (ι : R₀ →+ R)
  closed n := (φ.closed n).preimage ι.continuous
  one_mem n := by simpa using φ.one_mem n
  mul_mem h k := by simpa using φ.mul_mem h k
  copy_mem g _ _ h := by simpa using φ.copy_mem g h
  map_one' := by simp
  map_mul' h k := by simpa using φ.map_mul h k
  map_smul' g _ _ h := by simpa using φ.map_smul g h
  small n ε p := (φ.small n ε p).imp fun _ h => ⟨h.1, fun e m i l => h.2 (ι e) m (by rw [← map_mul, i]) (by simpa)⟩

@[simp] theorem comp_apply (ι : R₀ →ₒ R) (x) : φ.comp ι x = φ (ι x) := rfl
@[simp] theorem mem_dom_comp {ι : R₀ →ₒ R} {x} : x ∈ (φ.comp ι).dom n ↔ ι x ∈ φ.dom n := .rfl

variable {φ}

theorem Contracts.comp (h : φ.Contracts) (ι : R₀ →ₒ R) : (φ.comp ι).Contracts := fun _ x m => (h m).trans_eq (ι.rank_map x)

theorem Contracts.rank_idem (c : φ.Contracts) (h : x ∈ φ.dom n) (i : x * x = x) : ‖φ x‖ = ‖x‖ := by
  have := c (sub_mem (φ.one_mem n) h)
  rw [map_sub, φ.map_one', rank_one_sub i, rank_one_sub (by rw [← φ.map_mul h h, i])] at this
  linarith [c h]

end PartialHom

namespace Label
variable {u u' : Label R T} {v : Label R U} {c d e : Label R G}

def Bounded (u : Label R T) (φ : PartialHom R R') : Prop := ∃ n, u.In (φ.dom n)

theorem Bounded.exists_value (h : u.Bounded φ) : ∃ v : Label R' T, ∀ B, v B = φ (u B) := by
  obtain ⟨n, h⟩ := h
  have mul {A B} (a : MeasurableSet A) (b : MeasurableSet B) : φ (u A) * φ (u B) = φ (u (A ∩ B)) := by rw [← φ.map_mul (h A) (h B), u.mul a b]
  have add : IsAdditive {B | MeasurableSet B} fun B => φ (u B) := ⟨⟨.empty, fun _ => .compl, fun _ _ => .union⟩, mul, fun a => by simp [u.compl a]⟩
  refine ⟨⟨fun B => φ (u B), .ofMeasurable (fun B _ => .ofReal ‖φ (u B)‖) (by simp) fun B m d => ?_, mul, add.compl,
    fun a => by simp [Measure.real, Measure.ofMeasurable_apply _ a], fun a => by simp [u.junk a]⟩, fun _ => rfl⟩
  have M k : MeasurableSet (⋃ i ∈ Finset.range k, B i) := Finset.measurableSet_biUnion _ fun i _ => m i
  have l : Tendsto (fun k => φ (u (⋃ i ∈ Finset.range k, B i))) atTop (𝓝 (φ (u (⋃ i, B i)))) := Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨δ, q, s⟩ := φ.small n ε p
    refine (Metric.tendsto_nhds.1 (u.tendsto_iUnion m) δ q).mono fun k => ?_
    have := u.diff (.iUnion m) (M k)
    rw [inter_eq_right.2 (iUnion₂_subset_iUnion _ _)] at this
    simp only [dist_eq_norm', ← map_sub, ← this]; exact s _ (h _) (u.idem _)
  refine tendsto_nhds_unique ((ENNReal.tendsto_ofReal l.norm).congr fun k => ?_) (ENNReal.tendsto_nat_tsum _)
  induction k with
  | zero => simp
  | succ k q =>
    rw [Finset.sum_range_succ_comm, ← q, Finset.range_add_one, Finset.set_biUnion_insert, ← ENNReal.ofReal_add (by simp) (by simp)]
    exact congrArg _ (add.rank_union (m k) (M k) (disjoint_iUnion₂_right.2 fun i l => d (Finset.mem_range.1 l).ne'))

open Classical in
def value (u : Label R T) (φ : PartialHom R R') : Label R' T := if h : u.Bounded φ then h.exists_value.choose else const R' u.nonempty.some

@[simp] theorem bounded_const (x : T) : (const R x).Bounded φ := ⟨0, in_const (zero_mem _) (φ.one_mem _) x⟩
@[simp] theorem bounded_comp {ι : R₀ →ₒ R} {u : Label R₀ T} : u.Bounded (φ.comp ι) ↔ (u.image ι).Bounded φ := .rfl

namespace Bounded

theorem apply (h : u.Bounded φ) (B) : u.value φ B = φ (u B) := by rw [value, dite_eq_left h]; exact h.exists_value.choose_spec B
theorem value_eq {v} (h : u.Bounded φ) (e : ∀ B, MeasurableSet B → φ (u B) = Label.toFun v B) : u.value φ = v := ext fun B m => by rw [h.apply, e B m]
theorem map (h : u.Bounded φ) {f : T → U} {m} : (u.map f m).Bounded φ := h.imp fun _ h => h.map
theorem copy (h : u.Bounded φ) : (g • u).Bounded φ := h.imp fun _ h B => φ.copy_mem g (h B)
theorem pair : u.Bounded φ → v.Bounded φ → (u.pair v).Bounded φ := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, in_pair (φ.closed _) fun A B => φ.mul_mem (h A) (k B)⟩
theorem mul (h : c.Bounded φ) (k : d.Bounded φ) : (c * d).Bounded φ := (h.pair k).map
theorem inv (h : c.Bounded φ) : c⁻¹.Bounded φ := h.map
theorem value_in {S S'} (h : u.Bounded φ) (k : u.In S) (m : MapsTo φ S S') : (u.value φ).In S' := fun B => h.apply B ▸ m (k B)
theorem value_map (h : u.Bounded φ) {f : T → U} {m} : (u.map f m).value φ = (u.value φ).map f m := h.map.value_eq fun B b => by simp [b, h.apply]

theorem commute (h : u.Bounded φ) (k : v.Bounded φ) (c : u.Commute v) : (u.value φ).Commute (v.value φ) := fun A B => by
  rw [h.apply, k.apply]; obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k
  rw [commute_iff_eq, ← φ.map_mul (h A) (k B), ← φ.map_mul (k B) (h A), c A B]

theorem value_pair [StandardBorelSpace T] [StandardBorelSpace U] (h : u.Bounded φ) (k : v.Bounded φ) (c : u.Commute v) :
    (u.pair v).value φ = (u.value φ).pair (v.value φ) := by
  apply ext_parts <;> rw [← (h.pair k).value_map]
  exacts [by rw [c.pair_fst, (h.commute k c).pair_fst], by rw [c.pair_snd, (h.commute k c).pair_snd]]

theorem value_mul (h : c.Bounded φ) (k : d.Bounded φ) (m : c.Commute d) : (c * d).value φ = c.value φ * d.value φ := by
  simp only [mul_def, (h.pair k).value_map, h.value_pair k m]

theorem value_inv (h : c.Bounded φ) : c⁻¹.value φ = (c.value φ)⁻¹ := h.value_map

theorem value_comp {ι : R₀ →ₒ R} {u : Label R₀ T} (h : (u.image ι).Bounded φ) : u.value (φ.comp ι) = (u.image ι).value φ :=
  (bounded_comp.2 h).value_eq fun B _ => (h.apply B).symm

theorem law_value (h : u.Bounded φ) (c : φ.Contracts) : (u.value φ).law = u.law := Measure.ext fun B m => (measureReal_eq_measureReal_iff).1 <| by
  rw [← Label.rank _ m, ← u.rank m, h.apply, c.rank_idem (h.choose_spec B) (u.idem B)]

theorem eq_of_value (h : u.Bounded φ) (k : u'.Bounded φ) (c : φ.Contracts) (m : u.Commute u') (e : u.value φ = u'.value φ) : u = u' := by
  have key {u u' : Label R T} (h : u.Bounded φ) (k : u'.Bounded φ) (m : u.Commute u') (e : u.value φ = u'.value φ) {B} (b : MeasurableSet B) :
      u B = u B * u' B := by
    have := c.rank_idem (φ.mul_mem (h.choose_spec B) (k.choose_spec Bᶜ)) (by simp [(m _ _).symm.mul_mul_mul_comm])
    rw [φ.map_mul (h.choose_spec B) (k.choose_spec Bᶜ), ← h.apply, ← k.apply, e, eq_comm] at this
    simpa [Label.compl _ b, mul_sub, sub_eq_zero] using this
  exact ext fun B b => (key h k m e b).trans ((m B B).trans (key k h m.symm e.symm b).symm)

end Bounded

@[simp] theorem value_const (x : T) : (const R x).value φ = const R' x := (bounded_const x).value_eq fun B b => by
  classical simp [const_apply b, apply_ite φ]

@[simp] theorem value_one : (1 : Label R G).value φ = 1 := value_const _

@[simp] theorem smul_value : g • u.value φ = (g • u).value φ := by
  by_cases h : u.Bounded φ
  · exact (h.copy.value_eq fun B _ => by simp [h.apply, φ.map_smul g (h.choose_spec B)]).symm
  · have : ¬(g • u).Bounded φ := fun k => h (by simpa using k.copy (g := g⁻¹))
    simp [value, h, this]

theorem value_apart (h : u ⫫ z) : u.value φ ⫫ z := h.of (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Label.value_apart)

theorem IsMul.value (m : IsMul c d e) (h : c.Bounded φ) (k : d.Bounded φ) : IsMul (c.value φ) (d.value φ) (e.value φ) :=
  ⟨h.commute k m.commute, by rw [← h.value_mul k m.commute, m.eq]⟩

def valueOn (s : Frame →[Sym] Label R T) (φ : PartialHom R R') : Frame →[Sym] Label R' T := ⟨fun a => (s a).value φ, by simp⟩

@[simp] theorem valueOn_apply (s : Frame →[Sym] Label R T) : valueOn s φ a = (s a).value φ := rfl

theorem IsAct.value [StandardBorelSpace T] [MulAction G T] [MeasurableSMul₂ G T] (m : IsAct c u u') (h : c.Bounded φ) (k : u.Bounded φ) :
    IsAct (c.value φ) (u.value φ) (u'.value φ) :=
  ⟨h.commute k m.commute, by simp only [← m.eq, act, (h.pair k).value_map, h.value_pair k m.commute]⟩

end Label

namespace Link
variable {l m n : Link R G} {m' : Link R H}

def Bounded (m : Link R G) (φ : PartialHom R R') : Prop := ∃ n, m.EntryIdempotentsMem (φ.dom n)
def value (m : Link R G) (φ : PartialHom R R') : Link R' G := ⟨fun a b => (m a b).value φ, by simp [m.smul], fun h => by simp [m.junk h]⟩

@[simp] theorem value_apply : m.value φ a b = (m a b).value φ := rfl
@[simp] theorem value_one : (1 : Link R G).value φ = 1 := Link.ext (by simp)
@[simp] theorem bounded_one : (1 : Link R G).Bounded φ := ⟨0, in_one (φ.one_mem _)⟩
@[simp] theorem bounded_comp {ι : R₀ →ₒ R} {m : Link R₀ G} : m.Bounded (φ.comp ι) ↔ (m.image ι).Bounded φ := .rfl
theorem bounded_of (ab : a ⫫ b) (h : (m a b).Bounded φ) : m.Bounded φ := h.imp fun _ h => in_of ab h fun g _ => φ.copy_mem g

namespace Bounded

theorem label (h : m.Bounded φ) (a b) : (m a b).Bounded φ := h.imp fun _ h => h a b
theorem apply (h : m.Bounded φ) (a b B) : (m a b).value φ B = φ (m a b B) := (h.label a b).apply B
theorem inv (h : m.Bounded φ) : m⁻¹.Bounded φ := h.imp fun _ h => h.inv
theorem push (h : m.Bounded φ) (π : G →ₜ* H) : (m.push π).Bounded φ := h.imp fun _ h => h.push π
theorem reframe (h : m.Bounded φ) (f f') : (m.reframe f f').Bounded φ := h.imp fun _ h => h.reframe f f'
theorem prod : m.Bounded φ → m'.Bounded φ → (m.prod m').Bounded φ := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, in_prod (φ.closed _) h k fun _ p _ q => φ.mul_mem p q⟩
theorem mul : l.Bounded φ → m.Bounded φ → (l * m).Bounded φ := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, Link.in_mul (φ.closed _) h k fun _ p _ q => φ.mul_mem p q⟩
theorem value_in {S S'} (h : m.Bounded φ) (k : m.EntryIdempotentsMem S) (p : MapsTo φ S S') : (m.value φ).EntryIdempotentsMem S' := fun a b => (h.label a b).value_in (k a b) p

theorem value_eq {n : Link R' G} (h : m.Bounded φ) (e : ∀ a b B, φ (m a b B) = n a b B) : m.value φ = n :=
  Link.ext fun a b _ => (h.label a b).value_eq fun B _ => e a b B

theorem value_inv (h : m.Bounded φ) : m⁻¹.value φ = (m.value φ)⁻¹ := Link.ext fun a b _ => (h.label b a).value_inv
theorem value_push (h : m.Bounded φ) (π : G →ₜ* H) : (m.push π).value φ = (m.value φ).push π := Link.ext fun a b _ => (h.label a b).value_map (m := (map_continuous π).measurable)

theorem value_prod (h : m.Bounded φ) (k : m'.Bounded φ) : (m.prod m').value φ = (m.value φ).prod (m'.value φ) := Link.ext fun a b e => by
  simpa [e] using (h.label a.fst b.fst).value_pair (k.label a.snd b.snd) (Apart.labels (by apart))

end Bounded

theorem Comp.value (c : Comp l m n) (h : l.Bounded φ) (k : m.Bounded φ) : Comp (l.value φ) (m.value φ) (n.value φ) :=
  fun _ _ _ ab ac bc => (c ab ac bc).value (h.label ..) (k.label ..)

end Link

namespace Cover
variable {Y Y' : Cover R G} {Z : Cover R H} {m n : Link R G}

def Bounded (Y : Cover R G) (φ : PartialHom R R') : Prop := Y.toLink.Bounded φ

open Classical in
def value (Y : Cover R G) (φ : PartialHom R R') : Cover R' G := if h : Y.Bounded φ then ⟨_, Y.comp.value h h⟩ else 1

@[simp] theorem bounded_one : (1 : Cover R G).Bounded φ := Link.bounded_one
@[simp] theorem bounded_comp {ι : R₀ →ₒ R} {Y : Cover R₀ G} : Y.Bounded (φ.comp ι) ↔ (Y.image ι).Bounded φ := .rfl

namespace Bounded

theorem link (h : Y.Bounded φ) : Y.toLink.Bounded φ := h
theorem toLink_value (h : Y.Bounded φ) : (Y.value φ).toLink = Y.toLink.value φ := by rw [value, dite_eq_left h]
theorem apply (h : Y.Bounded φ) (a b B) : Y.value φ a b B = φ (Y a b B) := by simpa [h.toLink_value] using h.link.apply a b B
theorem push (h : Y.Bounded φ) (π : G →ₜ* H) : (Y.push π).Bounded φ := h.link.push π
theorem prod (h : Y.Bounded φ) (k : Z.Bounded φ) : (Y.prod Z).Bounded φ := h.link.prod k

theorem value_eq {X : Cover R' G} (h : Y.Bounded φ) (e : ∀ a b B, φ (Y a b B) = X a b B) : Y.value φ = X :=
  toLink_inj.1 (h.toLink_value.trans (h.link.value_eq e))

theorem value_push (h : Y.Bounded φ) (π : G →ₜ* H) : (Y.push π).value φ = (Y.value φ).push π := toLink_inj.1 <| by
  simp [(h.push π).toLink_value, h.toLink_value, h.link.value_push]

theorem value_prod (h : Y.Bounded φ) (k : Z.Bounded φ) : (Y.prod Z).value φ = (Y.value φ).prod (Z.value φ) := toLink_inj.1 <| by
  simp [(h.prod k).toLink_value, h.toLink_value, k.toLink_value, h.link.value_prod k]

end Bounded

@[simp] theorem value_one : (1 : Cover R G).value φ = 1 := toLink_inj.1 (by simp [bounded_one.toLink_value])

theorem IsIso.value (i : Y.IsIso Y' m) (h : m.Bounded φ) : (Y.value φ).IsIso (Y'.value φ) (m.value φ) := by
  have p : Y.Bounded φ := show Y.toLink.Bounded φ from i.comp_inv.eq ▸ h.mul h.inv
  have q : Y'.Bounded φ := show Y'.toLink.Bounded φ from i.inv_comp.eq ▸ h.inv.mul h
  exact ⟨p.toLink_value ▸ i.left.value p h, q.toLink_value ▸ i.right.value h q⟩

theorem IsIso.eq_of_value (i : Y.IsIso Y' m) (j : Y.IsIso Y' n) (c : φ.Contracts) (h : m.Bounded φ) (k : n.Bounded φ)
    (e : m.value φ = n.value φ) : m = n :=
  Link.ext fun a b ab => (h.label a b).eq_of_value (k.label a b) c (i.commute j ab) (congrArg (· a b) e)

theorem IsSection.value [StandardBorelSpace T] [MulAction G T] [MeasurableSMul₂ G T] {s : Frame →[Sym] Label R T} (i : Y.IsSection s)
    (h : Y.Bounded φ) (k : ∀ a, (s a).Bounded φ) : (Y.value φ).IsSection (valueOn s φ) := fun a b ab => by
  simpa [h.toLink_value] using (i ab).value (h.link.label a b) (k b)

theorem Solves.value {u} (i : Y.Solves u) (k : ∀ a, (u a).Bounded φ) : (Y.value φ).Solves (valueOn u φ) := fun a b ab => by
  have h : Y.Bounded φ := Link.bounded_of ab (i ab ▸ (k a).mul (k b).inv)
  simp [h.toLink_value, i ab, (k a).value_mul (k b).inv (Apart.labels (by apart)), (k b).value_inv]

end Cover

open Ser

def Ser.atZero : PartialHom (Ser F) F where
  toAddMonoidHom := coeff 0
  dom _ := Val 0
  closed _ := isClosed_val _
  one_mem _ := Val.one
  mul_mem := Val.mul_left
  copy_mem _ _ _ := Val.copy
  map_one' := by simp
  map_mul' := coeff_zero_mul
  map_smul' _ _ _ h := coeff_smul (Val.series h)
  small _ ε p := ⟨ε, p, fun _ h _ l => ((rk_one h).ge.trans (rk_le_rank ..)).trans_lt l⟩

@[simp] theorem Ser.atZero_apply (X : Ser F) : atZero X = coeff 0 X := rfl
theorem Ser.contracts_atZero : (atZero (F := F)).Contracts := fun _ _ h => (rk_one h).ge.trans (rk_le_rank ..)

@[simp] theorem Label.bounded_atZero {u : Label (Ser F) T} : u.Bounded atZero ↔ u.Poles 0 := by simp [Bounded, Poles, atZero]
@[simp] theorem Link.bounded_atZero {m : Link (Ser F) G} : m.Bounded atZero ↔ m.Poles 0 := by simp [Bounded, Poles, EntryIdempotentsMem, Label.Poles, atZero]
@[simp] theorem Cover.bounded_atZero {Y : Cover (Ser F) G} : Y.Bounded atZero ↔ Y.Poles 0 := Link.bounded_atZero
theorem Label.Poles.bounded {u : Label (Ser F) T} (h : u.Poles 0) : u.Bounded atZero := by simpa
theorem Link.Poles.bounded {m : Link (Ser F) G} (h : m.Poles 0) : m.Bounded atZero := by simpa
theorem Cover.Poles.bounded {Y : Cover (Ser F) G} (h : Y.Poles 0) : Y.Bounded atZero := by simpa
@[simp] theorem Label.value_C (u : Label F T) : (u.image C).value atZero = u := u.poles_C.bounded.value_eq (by simp)
@[simp] theorem Link.value_C (m : Link F G) : (m.image C).value atZero = m := Link.ext (by simp)
@[simp] theorem Cover.value_C (Y : Cover F G) : (Y.image C).value atZero = Y := Y.poles_C.bounded.value_eq (by simp)

end GaussianFoundations.Laurent
