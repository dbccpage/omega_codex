import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.Lines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.MixtureSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes
open Finset Matrix
open scoped UpperHalfPlane
variable {R H V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] {τ : Bool → ℍ} {ι : Type} {P Q : Submodule ℚ ℂ}
  {κ κ' : Kind} {b b' : ℂ} {w : ℂ × ℂ}

variable (τ ι P Q) in
structure Surface where
  q : Pair ι
  p : Plane τ ι q.f q.f'
  T : ℕ
  fits : p.Fits P T
  room : Room τ P Q
  ne_zero {κ : Kind} : Valid q κ → dir q κ ≠ 0
  α : ℂ
  mem : α ∈ Q
  notMem : α ∉ P

namespace Surface
variable (X : Surface τ ι P Q)

def Level (b : ℂ) (n : ℤ) : Prop := b - n * X.α ∈ P

def level (κ : Kind) (j : ℕ) : ℤ := 5 * (5 * j + three 3 2 1 κ)

def new (κ : Kind) (n : ℕ) : Finset ℂ := (range n).image fun j => level κ j * X.α

def lines (κ : Kind) : Finset ℂ := X.p.lines ∪ X.new κ (6 * X.T)

def small : Twist := (three (#X.p.Z : ℤ) #X.p.Y 0, X.p.c, X.p.c')

def twist : Twist := X.small + (three (X.T : ℤ) X.T (if X.q.f = X.q.f' then X.T else 0), -X.α, -2 * X.α)

theorem card_new (κ n) : #(X.new κ n) ≤ n := card_image_le.trans (card_range n).le

theorem card_lines (κ) : #(X.lines κ) ≤ 7 * X.T := by grw [lines, card_union_le, card_new, X.fits.card]; omega

theorem card_Y : #X.p.Y ≤ X.T := (card_le_card X.p.Y_subset).trans X.fits.card
theorem card_Z : #X.p.Z ≤ X.T := (card_le_card X.p.Z_subset).trans X.fits.card

@[simp] theorem new_zero : X.new κ 0 = ∅ := rfl

theorem mem_new {n} (j : Fin n) : level κ j * X.α ∈ X.new κ n := mem_image.2 ⟨j, mem_range.2 j.2, rfl⟩

theorem new_subset {n} (h : n ≤ 6 * X.T) : X.new κ n ⊆ X.lines κ := (image_subset_image (range_mono h)).trans subset_union_right

include X in
theorem mem_of_period {f} (h : b ∈ periods (τ f)) : b ∈ P := h.elim fun p e => e ▸ X.room.period f p

theorem level_mul (n : ℤ) : X.Level (n * X.α) n := by simp [Level]

theorem level_zero (h : b ∈ P) : X.Level b 0 := by simpa [Level]

theorem exists_level (h : b ∈ X.lines κ) : ∃ n, X.Level b n ∧ (n = 0 ∨ ∃ j, n = level κ j) := by
  obtain h | h := mem_union.1 h
  · exact ⟨0, X.level_zero (X.fits.lines h), .inl rfl⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 h; exact ⟨_, X.level_mul _, .inr ⟨j, rfl⟩⟩

section
variable {X} {n n' : ℤ}

theorem Level.mem (h : X.Level b n) : b ∈ Q := by simpa using add_mem (X.room.le h) (int_mul_mem n X.mem)

theorem Level.add (h : X.Level b n) (k : X.Level b' n') : X.Level (b + b') (n + n') := by
  unfold Level; convert P.add_mem h k using 1; push_cast; ring

theorem Level.sub (h : X.Level b n) (k : X.Level b' n') : X.Level (b - b') (n - n') := by
  unfold Level; convert P.sub_mem h k using 1; push_cast; ring

theorem Level.eq_zero (h : X.Level b n) (m : b ∈ P) : n = 0 := by
  by_contra z
  exact X.notMem ((P.smul_mem_iff (s := (n : ℚ)) (mod_cast z)).1 (by simpa [Rat.smul_def] using P.sub_mem m h))

theorem Level.cross (h : X.Level b n) (k : X.Level b' n') (κ κ') : X.Level (cross κ b κ' b') (cross κ n κ' n') := by
  cases κ <;> cases κ' <;> simp [Planes.cross, k, h.add k, h.sub k, k.sub h, X.level_zero]

end

theorem apart_of_level {J : Type} {y : J → ℂ} {n : J → ℤ} (h : ∀ j, X.Level (y j) (n j)) (k : n.Injective) (f) : Apart (τ f) y :=
  fun i j e m => e (k (sub_eq_zero.1 (((h i).sub (h j)).eq_zero (X.mem_of_period m))))

def on (U : Presheaf R V τ ι) (κ : Kind) (b : ℂ) : Submodule R (ℂ × ℂ → V) :=
  ⨅ _ : Valid X.q κ, (U.Γ (flavour X.q κ) (base X.q X.p.x κ b) (dir X.q κ) (deg κ X.twist.1) (tw κ b X.twist)).comap (.funLeft R V (pt κ b))

def onAll (U : Presheaf R V τ ι) : Submodule R (ℂ × ℂ → V) := ⨅ κ, (X.lines κ).inf (X.on U κ)

def point (U : Presheaf R V τ ι) (w : ℂ × ℂ) : Submodule R (ℂ × ℂ → V) := (U.fibre (place X.q X.p.x w)).comap (.proj w)

variable {X} {U : Presheaf R V τ ι}

theorem mem_on (v : Valid X.q κ) {Φ} : Φ ∈ X.on U κ b ↔
    (fun y => Φ (pt κ b y)) ∈ U.Γ (flavour X.q κ) (base X.q X.p.x κ b) (dir X.q κ) (deg κ X.twist.1) (tw κ b X.twist) := by rw [on, iInf_pos v]; rfl

theorem onAll_le (m : b ∈ X.lines κ) : X.onAll U ≤ X.on U κ b := iInf_le_of_le κ (inf_le m)

theorem on_le_point (v : Valid X.q κ) (h : offset κ w = b) : X.on U κ b ≤ X.point U w := fun Φ m => by
  obtain ⟨y, rfl⟩ := exists_pt h
  have := U.mem_fibre y ((mem_on v).1 m)
  rwa [base_add v] at this

theorem over_line (m : b ∈ X.lines κ) : Over Q (base X.q X.p.x κ b) :=
  (X.exists_level m).elim fun _ h => over_base (fun f i => X.room.le (X.fits.x f i)) h.1.mem

variable [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] [Fintype ι] {N : Numbers ι}
  {S : Stage R H τ N Q} {i : Fin N.n}

theorem onAll_mono : Monotone fun i => X.onAll (S.U i) := fun _ _ l =>
  iInf_mono fun _ => inf_mono_fun fun _ m => iInf_mono fun _ => Submodule.comap_mono (S.mono _ _ _ _ (over_line m) l)

variable (X) in
def total (L : Bundle τ ι) : Kind → ℤ := X.twist.1 + (ofBundle X.q X.p.x L).1

variable (X) in
def Good (L : Bundle τ ι) : Prop := ∀ κ, |(ofBundle X.q X.p.x L).1 κ| < X.T

variable (X i) in
structure Covers (L : Bundle τ ι) (E : ℝ) : Prop where
  rank : N.r i ≤ E
  line (κ : Kind) : N.r i * |entry (N.g i (flavour X.q κ)) (dir X.q κ) (dir X.q κ) - (dir X.q κ ⬝ᵥ L.M (flavour X.q κ) *ᵥ dir X.q κ : ℤ)| +
    N.e i (flavour X.q κ) (dir X.q κ) ≤ E

variable {L : Bundle τ ι} {E : ℝ} {K : Submodule R (ℂ × ℂ → N.Idx → H)}

theorem Covers.nonneg (c : X.Covers i L E) : 0 ≤ E := (N.r_nonneg i).trans c.rank

theorem cost_excess_point_le₂ (l : K ≤ X.point (S.U i.succ) w) (o : Over Q (place X.q X.p.x w)) : excess K (X.point (S.U i.castSucc) w) ≤ N.r i := by
  have := finMod S
  grw [point, excess_comap, excess_mono (Submodule.map_le_iff_le_comap.2 l) le_rfl, excess_of_ge (S.mono_fibre o i.castSucc_le_succ)]
  simp [S.dim_fibre i o]

theorem Covers.cost_excess_line_le (c : X.Covers i L E) (l : K ≤ X.onAll (S.U i.succ)) (m : b ∈ X.lines κ) {J : Type} [Fintype J] {y : J → ℂ}
    (o : ∀ j, y j ∈ Q) (ap : Apart (τ (flavour X.q κ)) y) (z : ∀ j, K ≤ X.point (S.U i.castSucc) (pt κ b (y j))) {D : ℕ}
    (h : deg κ (X.total L) ≤ D + Fintype.card J) : excess K (X.on (S.U i.castSucc) κ b) ≤ N.r i * D + E := by
  have r := N.r_nonneg i
  by_cases v : Valid X.q κ
  swap
  · have := c.nonneg; rw [on, iInf_neg v, excess_top]; positivity
  have := finDim S (over_line m) i.succ
  rw [on, iInf_pos v, excess_comap]
  refine le_trans (excess_mono ?_ le_rfl) ((S.upper i (deg κ X.twist.1) (tw κ b X.twist) (over_line m) (X.ne_zero v) o ap).trans ?_)
  · rintro _ ⟨Φ, k, rfl⟩
    exact ⟨(mem_on v).1 (onAll_le m (l k)), (Submodule.mem_iInf _).2 fun j => by rw [base_add v]; exact z j k⟩
  grw [← c.line κ, ← add_assoc, ← mul_add, deg_ofBundle X.p.x L v]
  gcongr
  rw [total, deg_add] at h
  refine max_le ?_ (by positivity)
  grw [← le_abs_self]; rify at h; linarith

theorem Covers.cost_excess_inf_lines_le [FinDim K] (c : X.Covers i L E) (l : K ≤ X.onAll (S.U i.succ)) {s Y : Finset ℂ} {m : ℕ} (hs : s ⊆ X.lines κ)
    (hm : #s ≤ m) (hY : Y ⊆ X.p.lines) (ap : Apart (τ (flavour X.q κ)) ((↑) : Y → ℂ))
    (z : ∀ b ∈ s, ∀ y ∈ Y, K ≤ X.point (S.U i.castSucc) (pt κ b y)) (n : Kind → ℕ) (D : ℕ) (n0 : n κ = 0)
    (hn : ∀ κ', n κ' ≠ 0 → Valid X.q κ' ∧ K ≤ (X.new κ' (n κ')).inf (X.on (S.U i.castSucc) κ'))
    (h : deg κ (X.total L) ≤ D + (n .row + n .col + n .diag + #Y)) : excess K (s.inf (X.on (S.U i.castSucc) κ)) ≤ m * (N.r i * D + E) := by
  have r := N.r_nonneg i
  have := c.nonneg
  grw [excess_finsetInf_le, ← hm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun b k => ?_
  obtain ⟨u, lu, hu⟩ := X.exists_level (hs k)
  have lv (j : Σ κ', Fin (n κ')) := lu.cross (X.level_mul (level j.1 j.2)) κ j.1
  have ne (j : Σ κ', Fin (n κ')) : j.1 ≠ κ := fun e => j.2.pos.ne' (e ▸ n0)
  have p (y : Y) : y.1 ∈ P := X.fits.lines (hY y.2)
  have off (j : Σ κ', Fin (n κ')) (y : Y) : cross κ b j.1 (level j.1 j.2 * X.α) - y ∉ periods (τ (flavour X.q κ)) := fun e => by
    have e := ((lv j).sub (X.level_zero (p y))).eq_zero (X.mem_of_period e)
    have d := ne j
    obtain ⟨_ | _ | _, j⟩ := j <;> cases κ <;> simp [cross, level] at d e hu <;> omega
  refine c.cost_excess_line_le (J := (Σ κ', Fin (n κ')) ⊕ Y) (y := Sum.elim (fun j => cross κ b j.1 (level j.1 j.2 * X.α)) (↑)) l (hs k)
    (Sum.rec (fun j => (lv j).mem) fun y => X.room.le (p y)) ?_ (Sum.rec (fun j => ?_) fun y => z b k y y.2) (by simpa [sum_kind] using h)
  · rintro (j | y) (j' | y') d
    · refine X.apart_of_level lv (fun j j' e => ?_) _ (Sum.inl_injective.ne_iff.1 d)
      have d := And.intro (ne j) (ne j')
      obtain ⟨_ | _ | _, j⟩ := j <;> obtain ⟨_ | _ | _, j'⟩ := j' <;> cases κ <;> simp [cross, level] at d e hu ⊢ <;> omega
    · exact off j y'
    · exact fun e => off j' y (AddSubgroup.sub_mem_comm_iff _ |>.1 e)
    · exact ap (Sum.inr_injective.ne_iff.1 d)
  · obtain ⟨v, l⟩ := hn j.1 j.2.pos.ne'
    exact l.trans ((inf_le (X.mem_new j.2)).trans (on_le_point v (offset_cross (ne j))))

theorem Covers.cost [FinDim K] (c : X.Covers i L E) (l : K ≤ X.onAll (S.U i.succ)) {s : Finset ℂ} {m : ℕ} (hs : s ⊆ X.lines κ) (hm : #s ≤ m)
    (n : Kind → ℕ) (D : ℕ) (n0 : n κ = 0) (hn : ∀ κ', n κ' ≠ 0 → Valid X.q κ' ∧ K ≤ (X.new κ' (n κ')).inf (X.on (S.U i.castSucc) κ'))
    (h : deg κ (X.total L) ≤ D + (n .row + n .col + n .diag)) : excess K (s.inf (X.on (S.U i.castSucc) κ)) ≤ m * (N.r i * D + E) :=
  c.cost_excess_inf_lines_le l hs hm (empty_subset _) (by simp [Apart, Pairwise]) (by simp) n D n0 hn (by simpa)

end Surface
