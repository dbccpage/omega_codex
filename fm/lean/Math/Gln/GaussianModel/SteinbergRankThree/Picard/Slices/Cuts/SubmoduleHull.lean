import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.AngleBounds

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Heart
open GaussianFoundations Lin.Map Set

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D d a m e : ι → ℕ} {R : Pencils ι S} {E : Graded R.sec D} [Complete E.L] {δ θ t t' : ℝ}
  (H : Heart R E d δ) {G X : E.L.Sub Unit} {F : (ι → ℕ) → E.L.Sub Unit}

structure Nice (t : ℝ) (F : (ι → ℕ) → E.L.Sub Unit) : Prop where
  good : H.Good F
  stable : Stable F
  low {b} : b ≤ d → H.Low b t (F b) ⊥
  high {b} : b ≤ d → H.High b (-1 - t) (F b)

structure IsHull (m : ι → ℕ) (t : ℝ) (a : ι → ℕ) (G : E.L.Sub Unit) (F : (ι → ℕ) → E.L.Sub Unit) : Prop extends H.Nice (t + δ) F where
  le : G ≤ F a
  sharp : H.High m (-1 - t) (F m)
  maps : ∀ {F' e s}, H.Good F' → Stable F' → s ∈ R.sec e → m + e ≤ d → H.High (m + e) (-1 - t) (F' (m + e)) → times E a (a + e) s G ≤ F' (a + e) →
    Maps F F' e s
  bound : ∀ {X}, H.High d (-1 - t) X → gen E a d G ≤ X → F d ≤ X

inductive Stage (m : ι → ℕ) (θ : ℝ) (G : E.L.Sub Unit) : E.L.Sub Unit → Prop
  | start : Stage m θ G G
  | iSup {α : Type} {X : α → E.L.Sub Unit} : (∀ i, Stage m θ G (X i)) → Stage m θ G (⨆ i, X i)
  | fill : ∀ {X}, Stage m θ G X → Stage m θ G (H.fill m θ X)
  | step : ∀ {F}, H.Good F → Stage m θ G (F m) → Stage m θ G (H.fill m θ (gen E 0 m (F 0)))

def Almost (m : ι → ℕ) (θ : ℝ) (X : E.L.Sub Unit) : Prop := ∀ F, H.Good F → X ≤ F m → H.Low (m + m) θ (gen E m (m + m) X) (F (m + m))

variable {H}

theorem Nice.mono (h : H.Nice t F) (l : t ≤ t') : H.Nice t' F := ⟨h.good, h.stable, fun p => (h.low p).mono l, fun p => (h.high p).mono (by linarith)⟩

theorem Almost.fill (h : H.Almost m θ X) (i : θ ∈ Icc (-3) 1) (l : m + m ≤ d) (x : X ≤ E.top m) : H.Almost m θ (H.fill m θ X) := fun F g p =>
  have q := le_fill (H := H) (θ := θ) (le_self_add.trans l) x
  ((low_fill (le_self_add.trans l) x).gen l).trans (h F g (q.trans p)) i (gen_mono q)

variable [Fintype ι] (sp : Spans E e) (l : m + m ≤ d) (w : d ≤ D)
include l w

include sp in
theorem almost_gen (p : a + e ≤ m) (x : X ≤ E.top a) : H.Almost m θ (gen E a m X) := fun _ g h =>
  low_of_le l (H.le_top g _) ((gen_gen (l.trans w) x).trans (g.gen_le sp p le_self_add (l.trans w) x h))

theorem Almost.low (h : H.Almost m θ (F m)) (g : H.Good F) (i : θ ∈ Icc (-3) 1) (k : H.Low 0 1 (F 0) ⊥) :
    F m ≤ H.fill m θ (gen E 0 m (F 0)) ∧ H.Low m (θ + δ) (H.fill m θ (gen E 0 m (F 0))) (F m) := by
  replace k := k.gen_bot (le_self_add.trans l)
  obtain ⟨F', g', e⟩ := k.exists_good le_rfl i
  have le := e ▸ le_fill k.le k.left
  have le' := (g.le_gen (by simp) (k.le.trans w)).trans le
  obtain ⟨p, q⟩ := degree_induction (P := fun c => gen E c (m + c) (F c) ≤ F' (m + c) ∧ H.Low (m + c) θ (F' (m + c)) (gen E c (m + c) (F c)))
    (a := 0) (b := m) (by simp) ⟨le, by simpa [e] using low_fill k.le k.left⟩ fun c j _ p h => by
      have q : m + c + Pi.single j 1 ≤ d := by grw [add_assoc, p, l]
      rw [← add_assoc, g'.succ (q.trans w), g.succ (p.trans (k.le.trans w)), ← raise_gen (q.trans w) (H.le_top g c)]
      exact ⟨raise_mono h.1, h.2.raise q⟩
  exact e ▸ ⟨le', H.low_twist g g' (g.le g' (k.le.trans w) (l.trans w) le') k.le i (q.trans (h F g le_rfl) i p)⟩

include sp in
theorem exists_hull (p : a + e ≤ m) (d0 : 0 ≤ δ) (t0 : 0 ≤ t) (t1 : t + δ ≤ 1) (h : H.Low a t G ⊥) : ∃ F, H.IsHull m t a G F := by
  have i : -1 - t ∈ Icc (-3 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have j : t ∈ Icc (-3 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have md := le_self_add.trans l
  have mD := md.trans w
  have em := le_add_self.trans p
  have low {X} (s : H.Stage m (-1 - t) (gen E a m G) X) : H.Low m t X ⊥ ∧ H.Almost m (-1 - t) X := by
    induction s with
    | start => exact ⟨h.gen_bot md, almost_gen sp l w p h.left⟩
    | iSup _ ih => exact ⟨low_iSup md bot_le (ih · |>.1), fun F g x => by
        rw [gen_iSup]; exact low_iSup l (H.le_top g _) fun i => (ih i).2 F g (iSup_le_iff.1 x i)⟩
    | fill _ ih => exact ⟨ih.1.fill j (by linarith), ih.2.fill i l ih.1.left⟩
    | step g _ ih =>
      have k := (g.low (b := 0) j (by simp) ih.1).mono t1
      obtain ⟨x, y⟩ := ih.2.low l w g i k
      exact ⟨(y.mono (by linarith)).trans ih.1 j x, (almost_gen sp l w (by simpa) k.left).fill i l (k.gen md).left⟩
  let X := ⨆ X : {X // H.Stage m (-1 - t) (gen E a m G) X}, X.1
  have s : H.Stage m _ _ X := .iSup (·.2)
  obtain ⟨F, g, q⟩ := (low s).1.exists_good j.2 i
  have max {Y} (y : H.Stage m _ _ Y) : Y ≤ F m := (le_iSup Subtype.val ⟨Y, y⟩ : Y ≤ X).trans (q ▸ le_fill md (low s).1.left)
  have high := q ▸ high_fill i md (low s).1.left
  replace s := q ▸ s.fill
  have lo {b} (l : b ≤ d) := g.low j l (low s).1
  refine ⟨F, ⟨g, g.stable sp em mD ((le_fill md (gen_le_top mD (H.le_top g 0))).trans (max (.step g s))), lo,
    fun l => sub_sub (-1) t δ ▸ g.high w ⟨by linarith, by linarith⟩ md high ((lo l).mono t1)⟩, ?_, high, fun {F' c u} g' st mem r hi le => ?_, fun {Y} hi le => ?_⟩
  · refine degree_induction (P := fun b => gen E a b G ≤ F b → G ≤ F a) (le_self_add.trans p)
      ((times_one (h.le.trans w) h.left).ge.trans (R.hom_one a).le_gen).trans (fun c k _ r ih x => ?_) (max .start)
    replace r := r.trans mD
    exact ih <| g.le_of_raise r (gen_le_top (le_self_add.trans r) h.left) <|
      (sup_le (R.hom_x ..).le_gen (R.hom_x ..).le_gen).trans ((gen_gen r h.left).trans x)
  · have hom (a) : R.Hom a (a + c) u := ⟨c, rfl, mem⟩
    have rD := r.trans w
    have start {a G} (x : G ≤ E.top a) (le : times E a (a + c) u G ≤ F' (a + c)) : times E m (m + c) u (gen E a m G) ≤ F' (m + c) :=
      ((hom a).times_gen (add_left_comm ..) rD x).trans_le (st.gen_le rD le)
    have fill {X} (x : X ≤ E.top m) := ((low_fill md x).times (hom m) r).le_of_high hi
    refine g.maps g' mem rfl rD ?_
    generalize F m = Y at s
    induction s with
    | start => exact start h.left le
    | iSup _ ih => simpa only [times_iSup, iSup_le_iff]
    | fill s ih => exact fill (low s).1.left ih
    | step g _ ih => exact fill (gen_le_top mD (H.le_top g 0)) (start (H.le_top g 0) (g.maps g' mem rfl rD ih rfl (le_trans (by simp) rD)))
  · have fill {X} (x : X ≤ E.top m) := ((low_fill md x).gen le_rfl).le_of_high hi
    refine (g.le_gen md w).trans ?_
    generalize F m = Z at s
    induction s with
    | start => exact (gen_gen w h.left).trans le
    | iSup _ ih => simpa only [gen_iSup, iSup_le_iff]
    | fill s ih => exact fill (low s).1.left ih
    | step g _ ih => exact fill (gen_le_top mD (H.le_top g 0)) <| (gen_gen w (H.le_top g 0)).trans <|
        (g.gen_le_gen sp (by simp) (by grw [em, l]) w).trans ih

end SteinbergRankThree.Picard.Slices.Heart
