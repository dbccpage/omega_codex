import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs
import Gln.GaussianModel.Foundations.Laurent.Series.Substitution

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser
variable {R R' F F' : Type} [OpField R] [OpField R'] [OpField F] [OpField F'] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {a b : Frame} {D D' r : ℝ} {s : Scalar (Ser F)}
set_option linter.unusedSectionVars false

theorem Label.In.one_mem {u : Label R T} {S} (h : u.In S) : 1 ∈ S := u.univ ▸ h univ
theorem Label.In.zero_mem {u : Label R T} {S} (h : u.In S) : 0 ∈ S := u.empty ▸ h ∅

theorem Label.in_of_measurable {u : Label R T} {S} (h : ∀ B, MeasurableSet B → u B ∈ S) : u.In S := fun B => by
  by_cases m : MeasurableSet B
  exacts [h B m, u.junk m ▸ u.empty ▸ h ∅ .empty]

theorem Frame.exists_two : ∃ a b : Frame, a ⫫ b := (Frame.exists_fresh (default : Frame)).imp fun _ h => ⟨_, h⟩

namespace Link
variable {l m n : Link R G} {S S' : Set R} {A : AddSubgroup R}

def EntryIdempotentsMem (m : Link R G) (S : Set R) : Prop := ∀ a b, (m a b).In S

theorem in_of_apart (h : ∀ a b, a ⫫ b → (m a b).In S) : m.EntryIdempotentsMem S := fun a b => by
  obtain ⟨c, d, k⟩ := Frame.exists_two
  by_cases e : a ⫫ b
  exacts [h a b e, m.junk e ▸ in_const (h c d k).zero_mem (h c d k).one_mem _]

theorem in_of (ab : a ⫫ b) (h : (m a b).In S) (k : ∀ g : Sym, ∀ x ∈ S, g • x ∈ S) : m.EntryIdempotentsMem S := in_of_apart fun _ _ e B => by
  obtain ⟨g, rfl, rfl⟩ := Frame.exists_perm₂ ab e
  rw [← smul]; exact k g _ (h B)

theorem EntryIdempotentsMem.mono (h : m.EntryIdempotentsMem S) (s : S ⊆ S') : m.EntryIdempotentsMem S' := fun a b => (h a b).mono s
theorem EntryIdempotentsMem.one_mem (h : m.EntryIdempotentsMem S) : 1 ∈ S := (h default default).one_mem
theorem EntryIdempotentsMem.inv (h : m.EntryIdempotentsMem S) : m⁻¹.EntryIdempotentsMem S := fun a b => (h b a).inv
theorem EntryIdempotentsMem.push (h : m.EntryIdempotentsMem S) (π : G →ₜ* H) : (m.push π).EntryIdempotentsMem S := fun a b => (h a b).map (m := (map_continuous π).measurable)
theorem EntryIdempotentsMem.reframe (h : m.EntryIdempotentsMem S) (f f') : (m.reframe f f').EntryIdempotentsMem S := in_of_apart fun _ _ e => by simpa [e] using h _ _
theorem in_one (h : 1 ∈ A) : (1 : Link R G).EntryIdempotentsMem A := fun _ _ => in_const A.zero_mem h _

theorem in_prod {n : Link R H} (cl : IsClosed (A : Set R)) (h : m.EntryIdempotentsMem S) (k : n.EntryIdempotentsMem S') (p : ∀ x ∈ S, ∀ y ∈ S', x * y ∈ A) : (m.prod n).EntryIdempotentsMem A :=
  in_of_apart fun _ _ e => prod_apply (m := m) (m' := n) e ▸ in_pair cl fun _ _ => p _ (h _ _ _) _ (k _ _ _)

theorem Comp.in (c : Comp l m n) (cl : IsClosed (A : Set R)) (h : l.EntryIdempotentsMem S) (k : m.EntryIdempotentsMem S') (p : ∀ x ∈ S, ∀ y ∈ S', x * y ∈ A) : n.EntryIdempotentsMem A :=
  in_of_apart fun a b e => by
    obtain ⟨d, f⟩ := Frame.exists_fresh (a, b); rw [apart_prod] at f
    exact (c f.1.symm e f.2).eq ▸ in_mul cl fun _ _ => p _ (h _ _ _) _ (k _ _ _)

protected theorem in_mul (cl : IsClosed (A : Set R)) (h : l.EntryIdempotentsMem S) (k : m.EntryIdempotentsMem S') (p : ∀ x ∈ S, ∀ y ∈ S', x * y ∈ A) : (l * m).EntryIdempotentsMem A := by
  by_cases e : ∃ n, Comp l m n
  · obtain ⟨n, c⟩ := e; exact c.eq ▸ c.in cl h k p
  · rw [show l * m = 1 from dite_eq_right e]; exact in_one (by simpa using p _ h.one_mem _ k.one_mem)

end Link

namespace Label
variable {u : Label (Ser F) T} {v : Label (Ser F) U} {c d : Label (Ser F) G}

def Poles (u : Label (Ser F) T) (D : ℝ) : Prop := u.In (Val (F := F) (-D))

def Meromorphic (u : Label (Ser F) T) : Prop := ∃ D, u.Poles D

theorem Poles.val (h : u.Poles D) (B) : u B ∈ Val (-D) := h B
theorem Poles.nonneg (h : u.Poles D) : 0 ≤ D := not_lt.1 fun l => one_ne_zero (Val.idem_eq_zero (In.one_mem h) (mul_one _) (by linarith))
theorem Poles.mono (h : u.Poles D) (l : D ≤ D') : u.Poles D' := fun B => Val.mono (h B) (by linarith)
theorem Poles.map (h : u.Poles D) {f : T → U} {m} : (u.map f m).Poles D := In.map h
theorem Poles.inv (h : c.Poles D) : c⁻¹.Poles D := h.map
theorem Poles.pair (h : u.Poles D) (k : v.Poles D') : (u.pair v).Poles (D + D') := in_pair (isClosed_val _) fun A B => Val.mul_le (h A) (k B)
theorem Poles.mul (h : c.Poles D) (k : d.Poles D') : (c * d).Poles (D + D') := (h.pair k).map
theorem Poles.act [MulAction G T] [MeasurableSMul₂ G T] (h : c.Poles D) (k : u.Poles D') : (c.act u).Poles (D + D') := (h.pair k).map
theorem poles_const (x : T) : (const (Ser F) x).Poles 0 := in_const (zero_mem _) (by simp) _
theorem poles_C (u : Label F T) : (u.image C).Poles 0 := fun _ => by simp
theorem poles_zero_iff : u.Poles 0 ↔ ∀ B, u B ∈ Val 0 := by simp [Poles, In]
@[simp] theorem poles_smul {g : Sym} : (g • u).Poles D ↔ u.Poles D := by simp [Poles, In]

theorem poles_image_iff {φ : Ser F →ₒ Ser F'} (h : Scales φ r) : (u.image φ).Poles D ↔ u.Poles (D / r) := by
  simp [Poles, In, h.mem_val_iff, neg_div]

@[simp] theorem poles_map_iff {φ : F →ₒ F'} : (u.image (Ser.map φ)).Poles D ↔ u.Poles D := by simp [Poles, In]

theorem Poles.image {φ : Ser F →ₒ Ser F'} (h : u.Poles D) (k : Scales φ r) : (u.image φ).Poles (r * D) := by
  simpa [poles_image_iff k, k.pos.ne']

theorem Meromorphic.series (h : u.Meromorphic) (B) : u B ∈ series F := let ⟨_, h⟩ := h; Val.series (h B)

end Label

namespace Link
variable {l m n : Link (Ser F) G} {m' : Link (Ser F) H} {φ : Ser F →ₒ Ser F'}

def Poles (m : Link (Ser F) G) (D : ℝ) : Prop := ∀ a b, (m a b).Poles D
def Meromorphic (m : Link (Ser F) G) : Prop := ∃ D, m.Poles D

theorem poles_of (ab : a ⫫ b) (h : (m a b).Poles D) : m.Poles D := in_of ab h fun _ _ => Val.copy
theorem Poles.val (h : m.Poles D) (a b B) : m a b B ∈ Val (-D) := h a b B
theorem Poles.nonneg (h : m.Poles D) : 0 ≤ D := (h default default).nonneg
theorem Poles.mono (h : m.Poles D) (l : D ≤ D') : m.Poles D' := fun a b => (h a b).mono l
theorem Poles.inv (h : m.Poles D) : m⁻¹.Poles D := EntryIdempotentsMem.inv h
theorem Poles.push (h : m.Poles D) (π : G →ₜ* H) : (m.push π).Poles D := EntryIdempotentsMem.push h π
theorem Poles.reframe (h : m.Poles D) (f f') : (m.reframe f f').Poles D := EntryIdempotentsMem.reframe h f f'
theorem Poles.prod (h : m.Poles D) (k : m'.Poles D') : (m.prod m').Poles (D + D') := in_prod (isClosed_val _) h k fun _ p _ q => Val.mul_le p q
theorem Poles.mul (h : l.Poles D) (k : m.Poles D') : (l * m).Poles (D + D') := Link.in_mul (isClosed_val _) h k fun _ p _ q => Val.mul_le p q
theorem Comp.poles (c : Comp l m n) (h : l.Poles D) (k : m.Poles D') : n.Poles (D + D') := c.eq ▸ h.mul k
theorem poles_one : (1 : Link (Ser F) G).Poles 0 := fun _ _ => poles_const _
theorem poles_C (m : Link F G) : (m.image C).Poles 0 := fun _ _ => Label.poles_C _
theorem poles_zero_iff : m.Poles 0 ↔ ∀ a b B, m a b B ∈ Val 0 := by simp [Poles, Label.poles_zero_iff]

theorem poles_ratio {u v : Frame →[Sym] Label (Ser F) G} (h : ∀ a, (u a).Poles D) (k : ∀ a, (v a).Poles D') : (ratio u v).Poles (D + D') :=
  in_of_apart fun a b e => ratio_apply (u := u) e ▸ (h a).mul (k b).inv

theorem poles_image_iff (h : Scales φ r) : (m.image φ).Poles D ↔ m.Poles (D / r) := by simp [Poles, Label.poles_image_iff h]
@[simp] theorem poles_map_iff {φ : F →ₒ F'} : (m.image (Ser.map φ)).Poles D ↔ m.Poles D := by simp [Poles]
theorem Poles.image (h : m.Poles D) (k : Scales φ r) : (m.image φ).Poles (r * D) := fun a b => (h a b).image k
theorem Poles.map (h : m.Poles D) (φ : F →ₒ F') : (m.image (Ser.map φ)).Poles D := poles_map_iff.2 h
theorem Poles.subst (h : m.Poles D) (p : 0 < ord s) : (m.image (subst s)).Poles (ord s * D) := h.image (scales_subst p)
theorem Poles.meromorphic (h : m.Poles D) : m.Meromorphic := ⟨D, h⟩
theorem Meromorphic.series (h : m.Meromorphic) (a b B) : m a b B ∈ series F := let ⟨_, h⟩ := h; Val.series (h a b B)

end Link

namespace Cover
variable {Y : Cover (Ser F) G} {Z : Cover (Ser F) H} {φ : Ser F →ₒ Ser F'}

def Poles (Y : Cover (Ser F) G) (D : ℝ) : Prop := Y.toLink.Poles D
def Meromorphic (Y : Cover (Ser F) G) : Prop := ∃ D, Y.Poles D

theorem Poles.link (h : Y.Poles D) : Y.toLink.Poles D := h
theorem Poles.val (h : Y.Poles D) (a b B) : Y a b B ∈ Val (-D) := h a b B
theorem Poles.nonneg (h : Y.Poles D) : 0 ≤ D := h.link.nonneg
theorem Poles.mono (h : Y.Poles D) (l : D ≤ D') : Y.Poles D' := h.link.mono l
theorem Poles.push (h : Y.Poles D) (π : G →ₜ* H) : (Y.push π).Poles D := h.link.push π
theorem Poles.reframe (h : Y.Poles D) (f) : (Y.reframe f).Poles D := h.link.reframe f f
theorem Poles.prod (h : Y.Poles D) (k : Z.Poles D') : (Y.prod Z).Poles (D + D') := h.link.prod k
theorem Poles.image (h : Y.Poles D) (k : Scales φ r) : (Y.image φ).Poles (r * D) := h.link.image k
theorem Poles.map (h : Y.Poles D) (φ : F →ₒ F') : (Y.image (Ser.map φ)).Poles D := h.link.map φ
theorem Poles.subst (h : Y.Poles D) (p : 0 < ord s) : (Y.image (subst s)).Poles (ord s * D) := h.link.subst p
theorem Poles.expand (h : Y.Poles D) {n : ℕ} (z : n ≠ 0) : (Y.image (expand n)).Poles (n * D) := h.image (scales_expand z)
theorem Poles.meromorphic (h : Y.Poles D) : Y.Meromorphic := ⟨D, h⟩
theorem poles_one : (1 : Cover (Ser F) G).Poles 0 := Link.poles_one
theorem poles_C (Y : Cover F G) : (Y.image C).Poles 0 := Link.poles_C _
theorem poles_zero_iff : Y.Poles 0 ↔ ∀ a b B, Y a b B ∈ Val 0 := Link.poles_zero_iff
theorem poles_image_iff (h : Scales φ r) : (Y.image φ).Poles D ↔ Y.Poles (D / r) := Link.poles_image_iff h
@[simp] theorem poles_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).Poles D ↔ Y.Poles D := Link.poles_map_iff

theorem Meromorphic.series (h : Y.Meromorphic) (a b B) : Y a b B ∈ series F := Link.Meromorphic.series h a b B
theorem Meromorphic.exists_nat (h : Y.Meromorphic) : ∃ n : ℕ, Y.Poles n := let ⟨D, h⟩ := h; ⟨_, h.mono (Nat.le_ceil D)⟩
theorem Meromorphic.push (h : Y.Meromorphic) (π : G →ₜ* H) : (Y.push π).Meromorphic := h.imp fun _ h => h.push π
theorem Meromorphic.reframe (h : Y.Meromorphic) (f) : (Y.reframe f).Meromorphic := h.imp fun _ h => h.reframe f
theorem Meromorphic.prod : Y.Meromorphic → Z.Meromorphic → (Y.prod Z).Meromorphic := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.prod k⟩
@[simp] theorem meromorphic_one : (1 : Cover (Ser F) G).Meromorphic := ⟨_, poles_one⟩
@[simp] theorem meromorphic_C (Y : Cover F G) : (Y.image C).Meromorphic := ⟨_, poles_C Y⟩

theorem meromorphic_image_iff (k : Scales φ r) : (Y.image φ).Meromorphic ↔ Y.Meromorphic :=
  ⟨fun ⟨_, h⟩ => ⟨_, (poles_image_iff k).1 h⟩, fun ⟨_, h⟩ => ⟨_, h.image k⟩⟩

@[simp] theorem meromorphic_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).Meromorphic ↔ Y.Meromorphic := meromorphic_image_iff (scales_map φ)

@[simp] theorem meromorphic_subst_iff : (Y.image (subst s)).Meromorphic ↔ Y.Meromorphic := by
  by_cases p : 0 < ord s
  exacts [meromorphic_image_iff (scales_subst p), by simp [subst_of_not_ord_pos p]]

@[simp] theorem meromorphic_expand_iff {n} : (Y.image (expand n)).Meromorphic ↔ Y.Meromorphic := meromorphic_subst_iff
theorem Meromorphic.image (h : Y.Meromorphic) (k : Scales φ r) : (Y.image φ).Meromorphic := (meromorphic_image_iff k).2 h
theorem Meromorphic.map (h : Y.Meromorphic) (φ : F →ₒ F') : (Y.image (Ser.map φ)).Meromorphic := by simpa
theorem Meromorphic.subst (h : Y.Meromorphic) (s) : (Y.image (subst s)).Meromorphic := by simpa
theorem Meromorphic.expand (h : Y.Meromorphic) (n) : (Y.image (expand n)).Meromorphic := by simpa

end Cover

macro_rules | `(tactic| val_bound) => `(tactic| with_reducible first
  | assumption | (apply Cover.Poles.val; assumption) | (apply Link.Poles.val; assumption) | (apply Label.Poles.val; assumption))

end GaussianFoundations.Laurent
