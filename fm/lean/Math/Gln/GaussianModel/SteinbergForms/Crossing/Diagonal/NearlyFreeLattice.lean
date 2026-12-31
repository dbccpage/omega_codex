import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LatticeExchange

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter
open Finset hiding mem_image mem_preimage
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {e E F f : ℝ × ℝ} {u v : SideOperator K} {B : Board K} {N a b a' b' d d' : Deg} {θ t s r : ℝ}
  {X : Deg → Deg → K.Mod Unit}
set_option linter.unusedSectionVars false

theorem Near.of_out' {X Y : K.Mod Unit} (c : core X ≤ core Y) (p : 0 < e.1) (l : e.1 ≤ t) (h : out t X Y ≤ e.1 * e.2) : Near e X Y := by
  obtain ⟨a, m, fix, k⟩ := exists_proj_act X (core X)
  have le : (1 - a).act X ≤ X := by grw [act_sub_le, k]; simp
  obtain ⟨f, -, e⟩ := exists_act_lat (M := (1 - a).act X) (by rw [core_act]; exact bot_unique (image_le_iff.2 fun x h => by simp [fix x h])) rfl
  have s : X ≤ (1 - a).act X ⊔ sub (core X) := by
    conv_lhs => rw [← act_one X, ← sub_add_cancel 1 a]
    grw [act_add_le, k, inf_le_right]
  rw [← e] at le s
  refine ((((Near.of_out (Y := f.submodulePreimage Y) (lat_within_ball _ 0) p l (h.trans' ?_)).act f).right (act_le_iff.2 le_rfl)).absorb (le_core_iff.1 c)).left s
  generalize lat (span ((1 - a).act X)) = M at le s ⊢
  rw [s.antisymm (sup_le le (sub_core_le X)), out, out, Hom.map_sup, twist_sub, sup_comm (twist t _), ← sup_assoc, sup_eq_left.2 (le_core_iff.1 c),
    len_sup_of_le (le_sup_of_le_left (le_core_iff.1 c)), len_act_eq _ _ ((within_twist ..).trans_le le_sup_right), ← act_twist]
  refine len_mono_right _ (fun x m => ?_) ((within_twist t _).trans_le (act_le_iff.1 le_sup_right))
  obtain ⟨y, r, _, ⟨z, k, rfl⟩, e⟩ := by simpa only [mem_preact, Lin.Sub.mem_sup, mem_act] using m
  exact Lin.Sub.mem_sup.2 ⟨x - z, (mem_preact _).2 (by simpa [← e]), z, k, by simp⟩

theorem Near.len_le {X Y : K.Mod Unit} (h : Near e X Y) (p : 0 ≤ θ) (u : freeRk X ≤ r) : out θ X Y ≤ e.1 * r + θ * e.2 := by
  have := h.1; grw [h.out_le p, ← size, size_eq_mul h.1, u]

namespace Board

@[simp] theorem core_plain : core (B.plain t a b) = B.z (a, 0) (b, 0) := by simp [plain]

@[simp] theorem span_plain : span (B.plain t a b) = B.w (a, 0) (b, 0) := by simp [plain, B.le]

theorem plain_anti (l : s ≤ t) : B.plain t a b ≤ B.plain s a b := sup_le_sup_right (twist_le_twist l le_rfl) _

theorem core_eq {Y} (h : Y ∈ Set.Icc (B.plain t a b) (B.plain s a b)) : core Y = B.z (a, 0) (b, 0) :=
  (h.2.within.core_le.trans_eq core_plain).antisymm (core_plain.ge.trans h.1.within.core_le)

namespace LeftSideLatticeData
variable {W : B.LeftSideLatticeData e E N} {W' : B.swap.LeftSideLatticeData e E N}

theorem Row.eventually_clamp (ρ : Row ι W W' b) (p : a ≤ N) (q : b ≤ N) (pos : 0 < E.2) {Y} (h : Near (E + E) (W.M (a + b, 0)) ((sub (ρ.rel a)).relPreimage Y)) :
    ∀ᶠ s in atTop, ∀ᶠ t in atTop, letI A := ρ.lattice a ⊓ B.plain (-s) a b ⊔ B.plain t a b; Near ((10 : ℝ) • E) (ρ.lattice a) A ∧ Near ((10 : ℝ) • E) A (ρ.lattice a) := by
  have z := (ρ.fn p).1
  let M := W.M (a + b, 0) ⊓ (sub (ρ.rel a)).relPreimage Y
  have k : Near _ _ M := (h.inf _).left (le_inf le_rfl le_rfl)
  filter_upwards [eventually_near (M := M) (Y := (sub (ρ.rel a)).relPreimage (B.plain 0 a b)) (inf_le_of_left_le ((W.le _).trans (lat_le_ball _))).within (by
    simp only [M, Hom.map_inf, Hom.map_relPreimage, span_sub, span_plain]
    exact inf_le_of_right_le fun _ m => mem_relPreimage.2 ((mem_relPreimage.1 m).imp fun _ r => ⟨(rel_prod.1 (ρ.rel_le a r.2)).2, r.2⟩)) z pos] with s m
  replace m : Near ((3 : ℝ) • E) (W.M (a + b, 0)) ((sub (ρ.rel a)).relPreimage (ρ.lattice a ⊓ B.plain (-s) a b)) := by
    refine (k.trans (((m.twist (-s)).inf (W.M (a + b, 0))).mono (by simp [M]) fun x => ?_)).weaken
    rw [Hom.map_relPreimage, twist_sub, show twist (-s) (B.plain 0 a b) = B.plain (-s) a b by simp [plain]]
    simp only [Lin.Sub.mem_inf, mem_relPreimage, lattice, mem_relImage]; grind
  have l := le_inf (ρ.le_lattice a) (show _ ≤ B.plain (-s) a b from le_sup_right)
  have c := (inf_le_right.within.core_le.trans_eq core_plain).antisymm (le_core_iff.2 l)
  obtain ⟨⟨x, -⟩, -, y⟩ := (ρ.joins p m q (Near.of_le inf_le_left).weaken c ⟨by simp; linarith, by simp; linarith⟩).ranks ((W.le _).trans (lat_le_ball _)).within
  filter_upwards [eventually_near (lat_within_ball (span (ρ.lattice a ⊓ B.plain (-s) a b)) 0) (span_lat _).le z pos] with t n
  refine ⟨((ρ.near_of p m l).right le_sup_left).weaken, ((Near.of_le inf_le_left).sup ((((((Near.near_of_excess_le₂ (e := (7 : ℝ) • E) (A := B.w (a, 0) (b, 0))
    (B := span (ρ.lattice a ⊓ B.plain (-s) a b)) (by simpa) ?_).inf (ball 0)).mono (inf_comm ..).le (inf_comm ..).le).twist t).trans (n.right inf_le_left)).absorb
      (ρ.le_lattice a))).right (sup_idem _).le |>.weaken⟩
  have w := W.count p q
  rw [exc, sup_eq_left.2 (B.le _ _)] at w; rw [exc, sup_eq_left.2 (inf_le_right.within.span_le.trans_eq span_plain)]
  rw [freeRk.eq_1 (ρ.lattice a ⊓ _), c] at y; simp only [Prod.smul_snd, smul_eq_mul] at x y ⊢; linarith

structure Good (W : B.LeftSideLatticeData e E N) (F : ℝ × ℝ) (X : Deg → Deg → K.Mod Unit) : Prop where
  keeps {d : Deg} {u : SideOperator K} : u ∈ W.L d → ∀ a b, u.act (X a b) ≤ X (a + d) b
  bounds : ∃ s t, ∀ a b, X a b ∈ Set.Icc (B.plain t a b) (B.plain s a b)
  side {b : Deg} : b ≤ N → ∃ G : Deg → _, (∀ {d u}, u ∈ W.L d → ∀ a, (u.prod u).act (G a) ≤ G (a + d)) ∧ ∀ {a}, a ≤ N → Joins F (B.z (a, 0) (b, 0)) (W.M (a + b, 0)) (X a b) (G a)
  near {u v : SideOperator K} {a a' b d d' : Deg} {t : ℝ} {f : ℝ × ℝ} : u ∈ W.L' d → v ∈ W.L' d' → a' + d' = a + d → a + d ≤ N → b ≤ N → 0 ≤ t →
    Near f (u.act (W.M (a + b, 0))) (twist t (v.act (W.M (a' + b, 0)))) → Near (f + (3 : ℝ) • F) (u.act (X a b)) (twist t (v.act (X a' b)) ⊔ sub (B.z (a + d, 0) (b, 0)))

theorem good_of (ρ : ∀ b ≤ N, Row ι W W' b) (keeps : ∀ {d u}, u ∈ W.L d → ∀ a b, u.act (X a b) ≤ X (a + d) b) (m : ∀ a b, X a b ∈ Set.Icc (B.plain t a b) (B.plain s a b))
    (l : E + E ≤ F) (h : ∀ a ≤ N, ∀ b q, Near F (W.M (a + b, 0)) ((sub ((ρ b q).rel a)).relPreimage (X a b)) ∧ Near F (X a b) ((ρ b q).lattice a)) : W.Good (F + F) X := by
  obtain ⟨f₁, f₂⟩ : 0 ≤ F.1 ∧ 0 ≤ F.2 := (h N le_rfl N le_rfl).1.pos
  obtain ⟨e₁, e₂⟩ : 0 ≤ E.1 ∧ 0 ≤ E.2 := (W.free le_rfl).pos
  obtain ⟨l₁, l₂⟩ : E.1 + E.1 ≤ F.1 ∧ E.2 + E.2 ≤ F.2 := id l
  have rel {d u b Y Y'} (q) (k : u ∈ W.L' d) (a) (h : u.act Y ≤ Y') :
      (u.prod u).act (sub ((ρ b q).rel a) ⊓ (W.M (a + b, 0)).prod Y) ≤ sub ((ρ b q).rel (a + d)) ⊓ (W.M (a + d + b, 0)).prod Y' :=
    le_inf (by grw [inf_le_left, Row.keeps_rel _ k]) (by grw [inf_le_right, act_prod, h, ((W.ops k).2 ..).2, add_right_comm])
  refine ⟨keeps, ⟨_, _, m⟩, fun {b} q => ⟨fun a => sub ((ρ b q).rel a) ⊓ (W.M (a + b, 0)).prod (X a b), fun k a => rel q (W.le_L k) a (keeps k ..),
    fun p => (ρ b q).joins p (h _ p b q).1.weaken q (h _ p b q).2.weaken (core_eq (m ..)) (le_add_of_le_of_nonneg l ⟨f₁, f₂⟩)⟩, fun {u v a a' b d d' t f} i k c p q z x => ?_⟩
  have j {a} (p : a ≤ N) := (ρ b q).joins (X := (ρ b q).lattice a ⊓ B.plain s a b) p (((h a p b q).1.inf _).mono (le_inf le_rfl le_rfl) fun x ⟨i, k⟩ =>
    mem_relPreimage.2 ((mem_relPreimage.1 k).imp fun y r => ⟨⟨mem_relImage.2 ⟨x, i, r.2⟩, (m a b).2 r.1⟩, r.2⟩)) q (Near.of_le inf_le_left).weaken
    ((inf_le_right.within.core_le.trans_eq core_plain).antisymm (le_core_iff.2 (le_inf (Row.le_lattice _ a) le_sup_right))) l
  have keep {d u} (k : u ∈ W.L' d) (a) := rel q k a (le_inf ((act_mono u inf_le_left).trans ((ρ b q).keeps_lattice k a)) ((act_mono u inf_le_right).trans (W.keeps_plain k s a b)))
  have p' := le_of_add_le_left (c ▸ p)
  have y := (j (le_of_add_le_left p)).near (j p') (j p) (keep i a) (c ▸ keep k a') z x
  exact ((((((h a (le_of_add_le_left p) b q).2.inf (B.plain s a b)).mono (le_inf (m a b).2 le_rfl) (inf_comm ..).le).act u).trans y).trans
    ((((((ρ b q).near_of p' (h a' p' b q).1 (le_sup_right.trans (m a' b).1)).left inf_le_left).act v).twist t).add _)).weaken

set_option maxHeartbeats 800000 in
theorem exists_good (ρ : ∀ b ≤ N, Row ι W W' b) (σ : ∀ a ≤ N, Row ι W' W a) (comm : ∀ a p b q, ∀ u ∈ (ρ b q).all, ∀ v ∈ (σ a p).all, ∀ x, u (v x) = v (u x))
    (apart : ∀ {d d'}, ∀ u ∈ W.L d, ∀ v ∈ W'.L d', u * v = v * u) (pos : 0 < E.2) (small : e + (Fintype.card ι : ℝ) • (e + (Fintype.card ι : ℝ) • (5 : ℝ) • e) ≤ E)
    (z : 0 < F.1) (one : F.1 ≤ 1) (size : ∀ a ≤ N, ∀ b ≤ N, exc (B.w (a, 0) (b, 0)) (B.z (a, 0) (b, 0)) ≤ r)
    (big : 2 * (#(Iic N) * #(Iic N) * (23 * (E.1 * r + E.2))) ≤ F.1 * F.2) : letI F := F + (20 : ℝ) • E
    ∃ X, W.Good (F + F) X ∧ W'.Good (F + F) fun b a => X a b := by
  have x (a p b q) := (ρ b q).near_lattice (σ a p) (comm a p b q) p q small
  have y (a p b q) := (σ a p).near_lattice (ρ b q) (fun u h v k x => (comm a p b q v k u h x).symm) q p small
  have e₁ := ((ρ N le_rfl).fn le_rfl).1
  let J := Set.Iic N
  obtain ⟨s, h, k⟩ := ((eventually_all.2 fun d : J × J => (ρ _ d.2.2).eventually_clamp d.1.2 d.2.2 pos (x _ d.1.2 _ d.2.2)).and
    (eventually_all.2 fun d : J × J => (σ _ d.1.2).eventually_clamp d.2.2 d.1.2 pos (y _ d.1.2 _ d.2.2))).exists
  obtain ⟨t, l, h, k⟩ := ((eventually_ge_atTop (-s)).and ((eventually_all.2 h).and (eventually_all.2 k))).exists
  have mem (Y a b) : Y ⊓ B.plain (-s) a b ⊔ B.plain t a b ∈ Set.Icc (B.plain t a b) (B.plain (-s) a b) := ⟨le_sup_right, sup_le inf_le_right (plain_anti l)⟩
  have keep {u : SideOperator K} {A A' C C' D D' : K.Mod Unit} (a : u.act A ≤ A') (c : u.act C ≤ C') (d : u.act D ≤ D') : u.act (A ⊓ C ⊔ D) ≤ A' ⊓ C' ⊔ D' :=
    (act_sup ..).trans_le (sup_le_sup (le_inf (by grw [inf_le_left, a]) (by grw [inf_le_right, c])) d)
  obtain ⟨X, m, left, right, near⟩ := exists_bistable (J := J) (L := fun a a' => {u | ∃ d, a.1 + d = a' ∧ u ∈ W.L d}) (R := fun a a' => {u | ∃ d, a.1 + d = a' ∧ u ∈ W'.L d})
    (lo := fun d => B.plain t d.1 d.2) (hi := fun d => B.plain (-s) d.1 d.2) (A := fun d => (ρ _ d.2.2).lattice d.1 ⊓ B.plain (-s) d.1 d.2 ⊔ B.plain t d.1 d.2)
    (B := fun d => (σ _ d.1.2).lattice d.2 ⊓ B.plain (-s) d.1 d.2 ⊔ B.plain t d.1 d.2) (fun _ ⟨_, _, p⟩ _ ⟨_, _, q⟩ => apart _ p _ q)
    (fun _ => .sup_sup (by simp) .rfl) ⟨fun _ => (mem ..).1, fun _ => (mem ..).2⟩ ⟨fun _ => (mem ..).1, fun _ => (mem ..).2⟩ (by
      simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> rintro b a ⟨_, _⟩ u ⟨d, rfl, m⟩ <;> replace m := W.le_L m
      exacts [keep (Row.keeps_lattice _ m _) (W.keeps_plain m ..) (W.keeps_plain m ..), W.keeps_plain m .., W.keeps_plain m ..])
    (by rintro b a ⟨_, _⟩ u ⟨d, rfl, m⟩; replace m := W'.le_L m; exact keep (Row.keeps_lattice _ m _) (W'.keeps_plain m ..) (W'.keeps_plain m ..))
  have bound {d : J × J} {Y Z} (m : Y ∈ Set.Icc (B.plain t d.1 d.2) (B.plain (-s) d.1 d.2)) (h : Near ((23 : ℝ) • E) Y Z) : out 1 Y Z ≤ 23 * (E.1 * r + E.2) :=
    (h.len_le (r := r) zero_le_one ((size _ d.1.2 _ d.2.2).trans' (by grw [freeRk, core_eq m, m.2.within.span_le, span_plain, exc, ← le_sup_left]))).trans_eq (by simp; ring)
  have u (d : J × J) := (ρ _ d.2.2).near_of d.1.2 (x _ d.1.2 _ d.2.2) ((σ ..).le_lattice _)
  have v (d : J × J) := (σ _ d.1.2).near_of d.2.2 (y _ d.1.2 _ d.2.2) ((ρ ..).le_lattice _)
  have sum {f : J × J → ℝ} (h : ∀ d, f d ≤ 23 * (E.1 * r + E.2)) : 2 * ∑ d, f d ≤ F.1 * F.2 := by
    grw [sum_le_card_nsmul _ _ _ fun d _ => h d, ← big]; simp [J]
  have up (d) := Near.of_out' (e := F) ((core_eq ⟨m.1 d, m.2 d⟩).trans (core_eq (mem ..)).symm).le z one
    ((near 1 zero_le_one d).1.trans (sum fun d => bound (mem ..) (((h d).2.trans (u d)).trans (k d).1).weaken))
  have down (d) := Near.of_out' (e := F) ((core_eq (mem ..)).trans (core_eq ⟨m.1 d, m.2 d⟩).symm).le z one
    ((near 1 zero_le_one d).2.trans (sum fun d => bound (mem ..) (((k d).2.trans (v d)).trans (h d).1).weaken))
  classical
  let Y (a b : Deg) := if h : a ≤ N ∧ b ≤ N then X (⟨a, h.1⟩, ⟨b, h.2⟩) else B.plain (-s) a b
  have eq {a b} (p q) : Y a b = X (⟨a, p⟩, ⟨b, q⟩) := dite_eq_left ⟨p, q⟩
  have icc (a b) : Y a b ∈ Set.Icc (B.plain t a b) (B.plain (-s) a b) := by
    by_cases c : a ≤ N ∧ b ≤ N
    · rw [eq c.1 c.2]; exact ⟨m.1 (⟨a, c.1⟩, ⟨b, c.2⟩), m.2 (⟨a, c.1⟩, ⟨b, c.2⟩)⟩
    rw [show Y a b = _ from dite_eq_right c]; exact ⟨plain_anti l, le_rfl⟩
  have f₂ : 0 ≤ F.2 := (up (⟨N, le_refl N⟩, ⟨N, le_refl N⟩)).pos.2
  have le : E + E ≤ F + (20 : ℝ) • E := ⟨by simp; linarith, by simp; linarith⟩
  refine ⟨Y, good_of ρ (fun {d u} m a b => ?_) icc le fun a p b q => ?_, good_of σ (fun {d u} m b a => ?_) (fun _ _ => icc ..) le fun b q a p => ?_⟩
  · by_cases c : a + d ≤ N ∧ b ≤ N
    · rw [eq c.1 c.2, eq (le_of_add_le_left c.1) c.2]; exact left _ ⟨d, rfl, m⟩
    grw [(icc a b).2, W.keeps_plain (W.le_L m)]; exact (show Y (a + d) b = B.plain (-s) (a + d) b from dite_eq_right c).ge
  · rw [eq p q]; let d : J × J := (⟨a, p⟩, ⟨b, q⟩)
    exact ⟨((x a p b q).trans (((k d).1.trans (down d)).relPreimage _)).weaken, (((up d).trans (k d).2).trans (v d)).weaken⟩
  · by_cases c : a ≤ N ∧ b + d ≤ N
    · rw [eq c.1 c.2, eq c.1 (le_of_add_le_left c.2)]; exact right _ ⟨d, rfl, m⟩
    grw [(icc a b).2]; exact (W'.keeps_plain (W'.le_L m) ..).trans (show Y a (b + d) = B.plain (-s) a (b + d) from dite_eq_right c).ge
  rw [eq p q]; let d : J × J := (⟨a, p⟩, ⟨b, q⟩)
  exact ⟨((y a p b q).trans ((((u d).trans (k d).1).trans (down d)).relPreimage _)).weaken, ((up d).trans (k d).2).weaken⟩

structure Labels (W : B.LeftSideLatticeData e E N) (θ : ℝ) (μ : Bool → Bool → Deg → ℝ) where
  (g p q : Bool → SideOperator K)
  one (d : Deg) : 1 ∈ W.L d
  mem (i) : g i ∈ W.L 1 ∧ p i ∈ W.L' 1 ∧ ∀ j, g i * q j ∈ W.L' (1 + 1)
  sum : g true + g false ∈ W.L 1 ∧ q true + q false ∈ W.L' 1
  onto {c : Deg} {u : SideOperator K} : c ≤ N + N → u = g true + g false ∨ u = q true + q false ∨ u ∈ Set.range p → Near E (W.M (c, 0)) (u.act (W.M (c, 0)))
  narrow {c} (i) : c ≤ N + N → Near E ((p i).act (W.M (c, 0))) (W.M (c, 0))
  low {c} (i j) : c ≤ N + N → Near (E + (0, μ i j c)) ((g i * q j).act (W.M (c, 0))) (twist θ (W.M (c + (1 + 1), 0)))

namespace Good
variable (h : W.Good F X) (k : W'.Good F fun b a => X a b)
include h

theorem sub_le (t a b) : sub (B.z (a, 0) (b, 0)) ≤ twist t (X a b) := let ⟨_, _, m⟩ := h.bounds; sub_le_twist.2 (le_sup_right.trans (m a b).1)

theorem rank (p : a ≤ N) (q : b ≤ N) : |freeRk (X a b) - freeRk (W.M (a + b, 0))| ≤ 2 * F.2 := by
  obtain ⟨_, -, j⟩ := h.side q; obtain ⟨⟨_, _⟩, _, _⟩ := (j p).ranks ((W.le _).trans (lat_le_ball _)).within
  rw [abs_le]; constructor <;> linarith

variable {μ μ' : Bool → Bool → Deg → ℝ} (L : W.Labels θ μ) (L' : W'.Labels θ μ') (p : a + (1 + 1) ≤ N) (q : b + (1 + 1) ≤ N)
include p q

theorem onto (m : u = L.g true + L.g false ∨ u = L.q true + L.q false ∨ u ∈ Set.range L.p) : Near (E + (3 : ℝ) • F) (X a b) (u.act (X a b) ⊔ sub (B.z (a + 1, 0) (b, 0))) := by
  simpa using h.near (v := u) (f := E) (W.le_L (L.one 1)) (by obtain rfl | rfl | ⟨i, rfl⟩ := m; exacts [W.le_L L.sum.1, L.sum.2, (L.mem i).2.1]) rfl (p.trans' (by simp)) (le_of_add_le_left q) le_rfl
    (by simpa using L.onto (add_le_add (le_of_add_le_left p) (le_of_add_le_left q)) m)

theorem low (z : 0 ≤ θ) (i j) : Near (E + (0, μ i j (a + b)) + (3 : ℝ) • F) ((L.g i).act ((L.q j).act (X a b))) (twist θ (X (a + 1 + 1) b)) := by
  simpa [add_assoc a, h.sub_le, -sub_le_twist] using h.near (f := E + (0, μ i j (a + b))) ((L.mem i).2.2 j) (W.le_L (L.one 0)) (add_zero _) p (le_of_add_le_left q) z
    (by simpa [add_right_comm a b] using L.low i j (add_le_add (le_of_add_le_left p) (le_of_add_le_left q)))

omit h p q in
theorem act_z (m : u ∈ W.L d) (a r) : u.act (sub (B.z (a, 0) r)) ≤ sub (B.z (a + d, 0) r) := by
  rw [act_sub, sub_le_sub_iff_le]; exact image_le_iff.2 fun _ x => mem_preimage.2 (((W.ops (W.le_L m)).2 a 0).1.z x)

include k
variable (slide : ∀ i, letI R := agree (B.z (a + 1, 0) (b + 1, 0)) (B.w (a, 0) (b, 0)) (B.w (a, 0) (b, 0)); Near E (sub (R (L.p i) (L'.p i))) (sub (R (L.q i) (L'.q i))))

include slide in
theorem near_label (i) : Near ((3 : ℝ) • E + (6 : ℝ) • F) ((L.q i).act (X a b)) ((L'.q i).act (X a b) ⊔ sub (B.z (a + 1, 0) (b + 1, 0))) := by
  have x := h.near (a := a) (f := E) (L.mem i).2.1 (W.le_L (L.one 1)) rfl (p.trans' (by simp)) (le_of_add_le_left q) le_rfl
    (by simpa using L.narrow i (add_le_add (le_of_add_le_left p) (le_of_add_le_left q)))
  simp only [act_one, twist_zero] at x
  have y := x.trans (((k.onto L' q p (.inr (.inr ⟨i, rfl⟩))).right (sup_le_sup_left ((act_one _).ge.trans (act_z (L.one 1) a _)) _)).absorb
    (le_sup_of_le_right ((act_one _).ge.trans (act_z (L'.one 1) b _))))
  have w : X a b ≤ sub (B.w (a, 0) (b, 0)) := let ⟨_, _, m⟩ := h.bounds; span_le_iff.1 ((m a b).2.within.span_le.trans_eq span_plain)
  have rel {Z A : K.Sub Unit} {u v : SideOperator K} {x y} : (sub (agree Z A A u v)).Rel x y ↔ (x ∈ sub A ∧ y ∈ sub A) ∧ sub.onMap u x - sub.onMap v y ∈ sub Z := by
    simp [agree, Lin.Sub.Rel, sub_eq_add_neg]
  have s := ((slide i).inf ((X a b).comap .snd)).act (.ofMat .fst)
  simp only [act_ofMat] at s
  refine ((((((y.approxInclusion_preact (L.p i)).inf (X a b)).mono (le_inf le_rfl (act_le_iff.1 le_rfl)) fun x m => ?_).trans s).act (L.q i)).right (act_le_iff.2 fun x m => ?_)).weaken
  · obtain ⟨m, _, ⟨y, k, rfl⟩, z, r, e⟩ := by simpa only [Lin.Sub.mem_inf, mem_preact, Lin.Sub.mem_sup, mem_act] using m
    exact mem_relPreimage.2 ⟨y, k, rel.2 ⟨⟨w m, w k⟩, by simpa [← e]⟩⟩
  obtain ⟨y, k, r⟩ := mem_relPreimage.1 m
  exact (mem_preact _).2 (Lin.Sub.mem_sup.2 ⟨_, (mem_act _).2 ⟨y, k, rfl⟩, _, (rel.1 r).2, by simp⟩)

include slide in
theorem upper (apart : ∀ i j, L.g i * L'.g j = L'.g j * L.g i) (z : 0 ≤ θ) (i j) (zero : μ' j (!j) (b + a) = 0) :
    Near ((6 : ℝ) • E + (15 : ℝ) • F + (0, μ i j (a + b))) ((L.g i * L'.g j).act (X a b)) (twist θ (X (a + 1 + 1) (b + 1 + 1))) := by
  have up (a b) := (act_one _).ge.trans (h.keeps (L.one 1) a b); have up' (a b) := (act_one _).ge.trans (k.keeps (L'.one 1) b a)
  have null : (L.g i * L'.g j).act (sub (B.z (a + 1, 0) (b + 1, 0))) ≤ twist θ (X (a + 1 + 1) (b + 1 + 1)) := by
    grw [← h.sub_le, ← act_z (L.mem i).1 (a + 1), act_mul]; exact act_mono _ (act_z (L'.mem j).1 ..)
  have x := ((h.near_label k L L' p q slide !j).act (L.g i * L'.g j)).trans ((((k.low L' q p z j !j).act (L.g i)).right
    (by grw [act_twist, h.keeps (L.mem i).1, up])).absorb null |>.left (by simp only [act_sup, act_mul, le_rfl]))
  have y := ((h.low L p q z i j).act (L'.g j)).right (Y' := twist θ (X (a + 1 + 1) (b + 1 + 1))) (by grw [act_twist, k.keeps (L'.mem j).1, up'])
  rw [← act_mul, ← apart] at y; rw [zero] at x
  refine (((h.onto L p q (.inr (.inl rfl))).act _).trans ((((x.sup y).right (sup_idem _).le).absorb null).left ?_)).weaken
  simp only [← act_sup]
  exact act_mono _ (sup_le_sup ((act_add_le ..).trans (by cases j <;> simp)) ((act_one _).ge.trans (act_z (L'.one 1) b _)))

theorem lower (z : 0 ≤ θ) (u : freeRk (X a b) ≤ r) : size θ (X a b) ≤
    len (((L.g true + L.g false) * (L'.g true + L'.g false)).act (X a b)) (twist θ (X (a + 1 + 1) (b + 1 + 1))) + ((2 * E.1 + 16 * F.1) * r + θ * (2 * E.2 + 16 * F.2)) := by
  have up (d a b) := (act_one _).ge.trans (h.keeps (L.one d) a b); have up' (d a b) := (act_one _).ge.trans (k.keeps (L'.one d) b a)
  set T := twist θ (X (a + 1 + 1) (b + 1 + 1)); set Y := ((L.g true + L.g false) * (L'.g true + L'.g false)).act (X a b)
  have top : X (a + 1) (b + 1) ≤ X (a + 1 + 1) (b + 1 + 1) := (up ..).trans (up' ..)
  have l : twist θ (X a b) ≤ T := twist_le_twist le_rfl (((up ..).trans (up' ..)).trans top)
  have w : Y ≲ T := (show Y ≤ _ by unfold Y; grw [act_mul, k.keeps L'.sum.1, h.keeps L.sum.1, top]).trans_within (within_twist ..)
  have null := (h.sub_le θ ..).trans (twist_le_twist le_rfl top)
  have x := ((h.onto L p q (.inl rfl)).trans ((((k.onto L' q p (.inl rfl)).act _).right (Y' := Y ⊔ T) (by
    rw [act_sup, ← act_mul]; exact sup_le_sup_left ((act_z L.sum.1 ..).trans null) _)).absorb
      (le_sup_of_le_right (((act_one _).ge.trans (act_z (L'.one 1) b _)).trans null)))).len_le z u
  have one : (1 : SideOperator K).prod (1 : SideOperator K) = 1 := by ext _ (_ | _) <;> simp
  obtain ⟨_, s, j⟩ := h.side q; obtain ⟨_, s', j'⟩ := k.side (le_of_add_le_left p)
  have y := ((((j (le_of_add_le_left p)).isometry (j p) (by simpa [one] using s (L.one (1 + 1)) a) z (W.isometry _ _ θ)).inf (X a b)).trans
    ((j' (le_of_add_le_left q)).isometry (j' q) (by simpa [one] using s' (L'.one (1 + 1)) b) z (W'.isometry _ _ θ))).left
    (X' := X a b ⊓ T) (le_inf inf_le_left (inf_le_inf (up' ..) (by simp only [T, add_assoc, le_rfl])))
  have v : X a b ≲ X a b ⊓ T := .inf .rfl ⟨θ, l⟩
  replace y := y.len_le z (u.trans' (sub_le_sub (rk_mono inf_le_left.within.span_le) (rk_mono v.core_le)))
  rw [out, sup_eq_left.2 (twist_le_twist le_rfl inf_le_left)] at y; rw [out, sup_assoc, sup_eq_left.2 l] at x
  have c := len_triangle (X a b) (Y ⊔ T) T ⟨θ, le_sup_of_le_right l⟩ (w.sup .rfl)
  rw [len_sup] at c; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at x y
  linarith only [x, y, c, len_eq_of_le_right (X a b) l (within_twist ..)]

end Good
end LeftSideLatticeData
end Board
end SteinbergForms.Crossing.Diagonal
