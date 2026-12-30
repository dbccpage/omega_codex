import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits RamanujanBound Degrees Filter Topology Finset Nets
open Subquot (Measured)
open Subquot.Measured (fin_mono gap_add gap_sup)

variable {L : Lin} {B B' J J' ι κ : Type} [Ring B] [Algebra ℚ B] [Ring B'] [Algebra ℚ B'] {𝒜 : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] [Fintype κ] [DecidableEq κ]
  {n W : ℕ} {A : Nets κ n}

local notation "gap" => Subquot.Measured.gap

theorem mem_image_blockMap {α β : Type} [Fintype α] [Fintype β] {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ j, Finite (τ j)] {f : ∀ i j, L.Map (σ i) (τ j)} {X y} :
    y ∈ (blockMap f).image (.sigma X) ↔ ∃ x : ∀ i, σ i → L.M, (∀ i, x i ∈ X i) ∧ ∀ j, ∑ i, f i j (x i) = fun k => y ⟨j, k⟩ := by
  simp only [Lin.Map.mem_image, Lin.Sub.mem_sigma, funext_iff, Sigma.forall, blockMap_apply, Finset.sum_apply]
  exact ⟨fun ⟨x, h⟩ => ⟨fun i k => x ⟨i, k⟩, h⟩, fun ⟨x, h⟩ => ⟨fun k => x k.1 k.2, h⟩⟩

theorem sigma_sup {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) : (.sigma fun a => X a ⊔ Y a) = Lin.Sub.sigma X ⊔ .sigma Y := by
  ext x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_sigma]
  refine ⟨fun h => ?_, fun ⟨u, a, v, b, e⟩ i => ⟨_, a i, _, b i, e ▸ rfl⟩⟩
  choose u a v b e using h
  exact ⟨fun k => u k.1 k.2, a, fun k => v k.1 k.2, b, funext fun k => congrFun (e k.1) k.2⟩

theorem Nets.defect_le_defect {C : Type*} [Category* C] [Abelian C] [SemiLength C] (N : A.Mod C) {U} (l : U ≤ W) : A.defect U N ≤ A.defect W N := A.defect_mono N l
theorem Nets.size_le_size {C : Type*} [Category* C] [Abelian C] [SemiLength C] (N : A.Mod C) {U} (l : U ≤ W) : A.size U N ≤ A.size W N := A.size_mono N l

section
variable [Measured L] [Finite ι] {X Y Z : L.Sub ι}

theorem gap_sup_sup (w : Measured.fin (X ⊔ (Y ⊔ Z)) Z) : gap X (Y ⊔ Z) = gap (X ⊔ Y) Z - gap Y Z := by
  rw [eq_sub_iff_add_eq, ← gap_sup X, ← gap_sup Y, gap_add le_sup_right le_sup_right w, ← sup_assoc, gap_sup]

theorem gap_anti (l : Z ≤ Y) (w : Measured.fin X Z) : gap X Y ≤ gap X Z := by
  have e (V : L.Sub ι) : (Y.comap (.snd - .fst)).relImage V = V ⊔ Y := by
    ext x; simp [Lin.Sub.Rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', Pi.sub_def]
  simpa only [e, sup_eq_right.2 l, gap_sup] using Measured.gap_relImage (Y.comap (.snd - .fst)) w

end

@[reducible] def Rep.comap (R : Rep L 𝒜 σ) (A : Degrees B' J') (φ : B' →+* B) (e : J' → J) (h : ∀ {a b s}, s ∈ A.hom a b → φ s ∈ 𝒜.hom (e a) (e b)) : Rep L A fun a => σ (e a) :=
  ⟨fun _ _ s => R.act _ _ (φ s), fun p q => by simp [R.act_add (h p) (h q)], fun p q => by simp [R.act_mul (h p) (h q)]⟩

def apart [Measured L] [Finite ι] (X Y : L.Sub ι) : ℝ := gap X Y + gap Y X

variable (ι κ n W) in
theorem Rep.Pair.exists_near (U : ℕ) : ∃ C : ℕ, ∀ {L : Lin} [Measured L] {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {σ : _ → Type} [∀ a, Finite (σ a)]
    {R : Rep L A.degrees σ} (T P Q : R.Pair), (∀ M : R.Pair, M.top ≤ T.top → T.bot ≤ M.bot → Tors S M.mod) → P.top ⊔ Q.top ≤ T.top → T.bot ≤ P.bot ⊓ Q.bot →
    |F P.mod.ranks - F Q.mod.ranks| + A.defect U P.mod ≤ C * (A.defect C Q.mod + ∑ a ∈ window κ C, (apart (P.top a) (Q.top a) + apart (P.bot a) (Q.bot a))) := by
  let V := U + W
  let c : ℕ := #(window κ V) * Fintype.card κ * 2 ^ n
  refine ⟨V + n + (4 * W + 1) * (2 * c + 1), fun {L _ A S ν} F σ _ R T P Q tors top bot => ?_⟩
  set C := V + n + (4 * W + 1) * (2 * c + 1)
  let mk {X Y} (x : R.Stable X) (y : R.Stable Y) (l : Y ≤ X) (t : X ≤ T.top) (b : T.bot ≤ Y) : R.Pair := ⟨X, Y, x, y, l, fun a => fin_mono (T.fin a) (t a) (b a)⟩
  have d (M : R.Pair) : A.defect V M.mod ≤ c * A.size C M.mod := by grw [A.defect_le_size, size_le_size _ (show V + n ≤ C from le_self_add)]; simp [c]
  have k (P Q M : R.Pair) (t : P.top ⊔ Q.top = M.top) (b : P.bot ⊔ Q.bot = M.bot) (top : M.top ≤ T.top) (bot : T.bot ≤ P.bot) :
      ∃ e ≥ 0, ∑ a ∈ window κ C, (gap (Q.top a) (P.top a) + gap (Q.bot a) (P.bot a)) = e ∧ |A.defect V M.mod - A.defect V P.mod| ≤ c * e ∧
        |F M.mod.ranks - F P.mod.ranks| ≤ 2 * W * (A.defect V M.mod + (c + 1) * e) := by
    have lt := le_sup_left.trans t.le
    have lb := le_sup_left.trans b.le
    let N := mk M.upper P.lower (P.le.trans lt) top bot
    let X := mk M.upper P.upper lt top (bot.trans P.le)
    let Y := mk M.lower P.lower lb (M.le.trans top) bot
    have x : P.mod.Ext N.mod X.mod := ext_of (inf_eq_right.2 P.le) ((sup_eq_left.2 P.le).trans (inf_eq_right.2 lt).symm) (sup_eq_left.2 lt)
    have y : Y.mod.Ext N.mod M.mod := ext_of (inf_eq_right.2 lb) ((sup_eq_left.2 lb).trans (inf_eq_right.2 M.le).symm) (sup_eq_left.2 M.le)
    have dx := A.defect_short V x.choose_spec.choose_spec
    have dy := A.defect_short V y.choose_spec.choose_spec
    have sx := A.size_nonneg C X.mod
    have sy := A.size_nonneg C Y.mod
    refine ⟨_, add_nonneg sx sy, by simp [size, X, Y, mk, ← t, ← b, sum_add_distrib, sup_comm (P.top _), sup_comm (P.bot _), gap_sup],
      by rw [abs_le]; constructor <;> linarith [d X, d Y], ?_⟩
    have w (M : R.Pair) : A.defect W M.mod ≤ A.defect V M.mod := defect_le_defect _ le_add_self
    have p := F.valid.ext (tors N top bot) x
    have q := F.valid.ext (tors N top bot) y
    have r := F.valid.abs_le (tors X top (bot.trans P.le))
    have s := F.valid.abs_le (tors Y (M.le.trans top) bot)
    grw [size_le_size _ (show W ≤ C by omega)] at r s
    grw [w, w, d X, show A.defect V P.mod ≤ A.defect V M.mod + c * (A.size C X.mod + A.size C Y.mod) by linarith [d X, d Y]] at p
    grw [w, w, d Y] at q
    rw [abs_le] at p q r s ⊢
    constructor <;> linarith
  let M := mk (P.upper.sup Q.upper) (P.lower.sup Q.lower) (sup_le_sup P.le Q.le) top (bot.trans inf_le_sup)
  obtain ⟨e, e0, se, de, fe⟩ := k P Q M rfl rfl top (bot.trans inf_le_left)
  obtain ⟨f, f0, sf, df, ff⟩ := k Q P M (sup_comm ..) (sup_comm ..) top (bot.trans inf_le_right)
  have q0 := A.defect_nonneg V Q.mod
  rw [abs_le] at de df
  rw [show ∑ a ∈ window κ C, (apart (P.top a) (Q.top a) + apart (P.bot a) (Q.bot a)) = e + f by simp only [← se, ← sf, apart, sum_add_distrib]; ring]
  grw [abs_sub_le _ (F M.mod.ranks), abs_sub_comm, fe, ff, defect_le_defect P.mod (show U ≤ V from le_self_add),
    show A.defect V P.mod ≤ A.defect V Q.mod + c * (e + f) by linarith, show A.defect V M.mod ≤ A.defect V Q.mod + c * (e + f) by nlinarith,
    ← defect_le_defect Q.mod (show V ≤ C by omega), ← show (4 * W + 1) * (2 * c + 1) ≤ C from le_add_self]
  push_cast; rw [← sub_nonneg]; ring_nf; positivity

theorem mem_sup_image {α : Type} [Fintype α] [Finite ι] {σ : α → Type} [∀ i, Finite (σ i)] {f : ∀ i, L.Map (σ i) ι} {X : ∀ i, L.Sub (σ i)} {y} :
    y ∈ univ.sup (fun i => (f i).image (X i)) ↔ ∃ x : ∀ i, σ i → L.M, (∀ i, x i ∈ X i) ∧ ∑ i, f i (x i) = y := by
  classical
  refine ⟨?_, fun ⟨x, m, e⟩ => e ▸ sum_mem fun i l => le_sup (f := fun i => (f i).image (X i)) l (Lin.Map.mem_image.2 ⟨_, m i, rfl⟩)⟩
  induction (univ : Finset α) using Finset.induction generalizing y with
  | empty => exact fun h => ⟨0, by simp, by simpa [eq_comm] using h⟩
  | insert i s n ih =>
    rw [sup_insert, Lin.Sub.mem_sup]; rintro ⟨_, a, _, b, rfl⟩
    obtain ⟨u, p, rfl⟩ := Lin.Map.mem_image.1 a
    obtain ⟨x, q, rfl⟩ := ih b
    exact ⟨Function.update x i u, (Function.forall_update_iff x fun i x => x ∈ X i).2 ⟨p, fun i _ => q i⟩,
      by simpa [n] using sum_congr rfl fun j m => by simp [ne_of_mem_of_not_mem m n]⟩

variable (𝒜 A) in
structure Shape (α : Type) where
  φ : A.B →+* B
  deg : Option α → (κ → ℕ) → J
  mem (k) {a b s} : s ∈ A.hom a b → φ s ∈ 𝒜.hom (deg k a) (deg k b)

namespace Shape
variable {α : Type} [Fintype α] [DecidableEq α] (𝔣 : Shape 𝒜 A α) (R : Rep L 𝒜 σ) {X Y : ∀ a, L.Sub (σ a)}

structure Row where
  form : α → B
  mem (k a) : form k ∈ 𝒜.hom (𝔣.deg (some k) a) (𝔣.deg none a)
  comm (k) {a b s} : s ∈ A.hom a b → Commute (form k) (𝔣.φ s)

abbrev rep (k : Option α := none) := R.comap A.degrees 𝔣.φ (𝔣.deg k) (𝔣.mem k)

omit [Fintype κ]

variable {R} in
omit [Fintype α] [DecidableEq α] in
theorem stable (h : R.Stable X) (k) : (𝔣.rep R k).Stable fun a => X (𝔣.deg k a) := ⟨fun m => h.mem (𝔣.mem k m), fun l => by simpa using h.one l⟩

abbrev zero (m : A.degrees.Block) : A.degrees.Block := { m with entry := 0, mem := fun _ _ => zero_mem _ }

namespace Row
variable {𝔣} (f g : 𝔣.Row)

def image (X : ∀ a, L.Sub (σ a)) (a) := univ.sup fun k => (R.act (𝔣.deg (some k) a) (𝔣.deg none a) (f.form k)).image (X _)

variable {R}

theorem stable (h : R.Stable X) : (𝔣.rep R).Stable (f.image R X) := by
  unfold image
  induction (univ : Finset α) using Finset.induction with
  | empty => exact .bot
  | insert k s _ ih => simpa only [sup_insert] using! ((𝔣.stable h k).image (R' := 𝔣.rep R) (φ := fun _ => R.act _ _ (f.form k)) fun _ _ _ x m _ => by
    have := R.act_mul (f.mem k _) (𝔣.mem _ m)
    rw [(f.comm k m).eq, R.act_mul (𝔣.mem _ m) (f.mem ..)] at this
    exact congr($this x).symm).sup ih

omit [DecidableEq α] in
theorem image_le (h : R.Stable X) (a) : f.image R X a ≤ X _ := Finset.sup_le fun k _ => h.image_le (f.mem k a)

open Classical in
abbrev block (m : A.degrees.Block) : 𝒜.Block where
  src := Sum.elim (fun x : m.α × α => 𝔣.deg x.2 (m.src x.1)) fun x : m.β × α => 𝔣.deg x.2 (m.tgt x.1)
  tgt j := 𝔣.deg none (m.tgt j)
  entry := Sum.elim (fun x j => 𝔣.φ (m.entry x.1 j) * f.form x.2) fun x j => if x.1 = j then g.form x.2 else 0
  mem := by
    rintro (⟨i, k⟩ | ⟨i, k⟩) j
    · exact 𝒜.mul_mem (𝔣.mem _ (m.mem i j)) (f.mem ..)
    · obtain rfl | n := eq_or_ne i j <;> simp [*, g.mem]

omit [DecidableEq α] in
theorem image_block (m : A.degrees.Block) :
    (blockMap fun i j => R.act ((f.block g m).src i) ((f.block g m).tgt j) ((f.block g m).entry i j)).image (.sigma fun i => X _) =
    (blockMap fun i j => (𝔣.rep R).act (m.src i) (m.tgt j) (m.entry i j)).image (.sigma fun i => f.image R X _) ⊔ .sigma fun j => g.image R X (m.tgt j) := by
  have z (a b) : R.act a b 0 = 0 := by simpa using R.act_add (zero_mem (𝒜.hom a b)) (zero_mem _)
  have e (x : ∀ i, σ ((f.block g m).src i) → L.M) (j) : ∑ i, R.act _ ((f.block g m).tgt j) ((f.block g m).entry i j) (x i) =
      ∑ i, (𝔣.rep R).act (m.src i) (m.tgt j) (m.entry i j) (∑ k : α, R.act (𝔣.deg k (m.src i)) _ (f.form k) (x (.inl (i, k)))) +
        ∑ k : α, R.act (𝔣.deg k (m.tgt j)) _ (g.form k) (x (.inr (j, k))) := (Fintype.sum_sum_type _).trans <| congrArg₂ _
    ((Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => .trans (sum_congr rfl fun k _ => congr($(R.act_mul (𝔣.mem _ (m.mem i j)) (f.mem k _)) _)) (map_sum ((𝔣.rep R).act (m.src i) (m.tgt j) (m.entry i j)) ..).symm))
    ((Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single j fun i n => sum_eq_zero fun _ _ => by simp [n, z]; rfl).trans (by simp; rfl)))
  refine le_antisymm (fun y h => ?_) fun y h => ?_
  · obtain ⟨x, l, k⟩ := mem_image_blockMap.1 h
    refine Lin.Sub.mem_sup.2 ⟨y - fun j : Σ j : m.β, σ (𝔣.deg none (m.tgt j)) => (∑ k : α, R.act (𝔣.deg k (m.tgt j.1)) _ (g.form k) (x (.inr (j.1, k)))) j.2,
      mem_image_blockMap.2 ⟨_, fun i => mem_sup_image.2 ⟨_, fun k => l (.inl (i, k)), rfl⟩, fun j => eq_sub_of_add_eq ((e x j).symm.trans (k j))⟩, _,
      Lin.Sub.mem_sigma.2 fun j => mem_sup_image.2 ⟨_, fun k => l (.inr (j, k)), rfl⟩, sub_add_cancel ..⟩
  · obtain ⟨u, a, v, b, rfl⟩ := Lin.Sub.mem_sup.1 h
    obtain ⟨x, l, k⟩ := mem_image_blockMap.1 a
    choose p mp ep using fun i => mem_sup_image.1 (l i)
    choose q mq eq using fun j => mem_sup_image.1 (Lin.Sub.mem_sigma.1 b j)
    exact mem_image_blockMap.2 ⟨Sum.rec (fun x => p x.1 x.2) fun x => q x.1 x.2, Sum.rec (fun _ => mp ..) fun _ => mq .., fun j => (e _ j).trans (by simp only [ep, eq, k]; rfl)⟩

variable [Measured L] (P : R.Pair)

abbrev pair : (𝔣.rep R).Pair :=
  have s := (g.stable P.upper).sup (𝔣.stable P.lower none)
  ⟨_, _, (f.stable P.upper).sup s, s, le_sup_right,
    fun _ => fin_mono (P.fin _) (sup_le (f.image_le P.upper _) (sup_le (g.image_le P.upper _) (P.le _))) le_sup_right⟩

theorem top_le (a) : (f.pair g P).top a ≤ P.top _ := sup_le (f.image_le P.upper _) (sup_le (g.image_le P.upper _) (P.le _))

theorem ranks_pair (m) : (f.pair g P).mod.ranks m = P.mod.ranks (f.block g m) - P.mod.ranks (f.block g (zero m)) := by
  have le {X} (s : (𝔣.rep R).Stable X) : (blockMap fun i j => (𝔣.rep R).act (m.src i) (m.tgt j) (m.entry i j)).image (.sigma fun i => X _) ≤ .sigma fun j => X _ := fun y h =>
    let ⟨_, l, k⟩ := mem_image_blockMap.1 h; Lin.Sub.mem_sigma.2 fun j => k j ▸ sum_mem fun i _ => s.mem (m.mem i j) (l i)
  have z (a b) : R.act a b 0 = 0 := by simpa using R.act_add (zero_mem (𝒜.hom a b)) (zero_mem _)
  simp only [Rep.Pair.ranks_mod, Rep.ranks]
  rw [f.image_block g m, f.image_block g (zero m), show (blockMap fun i j => (𝔣.rep R).act ((zero m).src i) ((zero m).tgt j) ((zero m).entry i j)) = 0 by simp [blockMap, z],
    Lin.Map.image_zero, bot_sup_eq, ← gap_sup_sup, ← gap_sup]
  · erw [sigma_sup _ fun i => (f.pair g P).bot (m.src i)]
    rw [Lin.Map.image_sup, sup_assoc, sup_eq_right.2 (le (f.pair g P).lower), gap_sup]
    exact congrArg _ (sigma_sup ..)
  · refine fin_mono (Measured.fin_sigma fun j => P.fin (𝔣.deg none (m.tgt j))) ?_ le_rfl
    grw [le (f.stable P.upper), ← sigma_sup, ← sigma_sup]
    exact fun x h => Lin.Sub.mem_sigma.2 fun j => f.top_le g P _ (Lin.Sub.mem_sigma.1 h j)

end Row
end Shape
end SteinbergForms.Lifting
