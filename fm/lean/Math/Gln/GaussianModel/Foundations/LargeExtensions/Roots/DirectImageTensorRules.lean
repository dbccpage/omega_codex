import Gln.GaussianModel.Foundations.LargeExtensions.Roots.TensorProduct
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Tensor L] [Degrees L] {ι κ I : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {P : Class L}
  {S T : Set Site} {D : ι → L.Div} {E : κ → L.Div} {s t : ℝ}

structure Mean (P : Class L) (T : Set Site) where
  {I : Type}
  cut : I → Cut L
  on_cut (i) : On T (cut i).E
  on_cut' (i) : On T (cut i).E'
  even {ι : Type} [Finite ι] {X : L.Sub ι} : P X → (∀ i, (cut i).Splits X) → ∀ i, rk ((cut i).part X) = rk (cut i).E * rk X
  small : Filter I
  pos : ∃ᶠ i in small, 0 < rk (cut i).E
  av : PartialRankEmbedding (On Tᶜ : Class L) L
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → P (av X)
  on {ι : Type} [Finite ι] {X : L.Sub ι} {S} : On Tᶜ X → T ⊆ S → On S X → On S (av X)
  bdl {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → Bdl X → Bdl (av X)
  deg_eq {ι : Type} [Finite ι] {X : L.Sub ι} (D) : On Tᶜ X → Bdl X → deg D (av X) = deg D X
  splits {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → ∀ i, (cut i).Splits (av X)
  near {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → Near cut small (av X) X

theorem Near.sup {c : I → Cut L} {l} {Z Z' : L.Sub ι} (n : Near c l X X') (n' : Near c l Z Z') (x : ∀ i, (c i).Splits X)
    (x' : ∀ i, (c i).Splits X') (z : ∀ i, (c i).Splits Z) (z' : ∀ i, (c i).Splits Z') : Near c l (X ⊔ Z) (X' ⊔ Z') := fun ε p => by
  filter_upwards [n _ (half_pos p), n' _ (half_pos p)] with i _ _
  rw [(x i).part_sup (z i), (x' i).part_sup (z' i)]; exact (dist_sup_sup ..).trans (by linarith)

variable [Invariant L] [Complete L]

theorem evenly_off {c : I → Cut L} (h : ∀ i, On Sᶜ (c i).E) (h' : ∀ i, On Sᶜ (c i).E') : Evenly c fun X : L.Sub ι => On S X ∧ Bdl X :=
  ⟨by simp, by simp, And.right, fun x y => ⟨(On S).inf x.1 y.1, Bdl.inf x.2 y.2⟩,
    fun D t x y l => ⟨on_harderNarasimhan_step₂ D ⟨x.2, y.2, l⟩ x.1 y.1 t, (hn D).step_mem ⟨x.2, y.2, l⟩ t⟩,
    fun x i => (c i).even_of_indep (On.indep_compl x.1 (h i)) (On.indep_compl x.1 (h' i))⟩

variable (b : Base P)
include b

theorem Mean.side (μ : Mean P T) (l : T ⊆ S) : Side P S μ.cut fun X : L.Sub ι => Bdl X ∧ P X ∧ On S X ∧ ∀ i, (μ.cut i).Splits X where
  bot := by simp [Cut.Splits]
  top := by simp [Cut.Splits, Cut.part, Cut.pow_sup]
  bdl := And.left
  inf := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨Bdl.inf a a', P.inf b b', (On S).inf c c', fun i => (d i).inf (d' i)⟩
  step D t := fun ⟨x, p, c, d⟩ ⟨y, q, c', d'⟩ l =>
    ⟨(hn D).step_mem ⟨x, y, l⟩ t, b.step D t p q ⟨x, y, l⟩, on_harderNarasimhan_step₂ D ⟨x, y, l⟩ c c' t, fun i => (d i).step (d' i) ⟨x, y, l⟩ t⟩
  even := fun ⟨_, p, _, d⟩ i => ⟨d i, μ.even p d i⟩
  mem x := x.2.1
  on x := x.2.2.1
  on_cut i := On.mono (μ.on_cut i) l
  on_cut' i := On.mono (μ.on_cut' i) l

theorem Mean.slopesLe (μ : Mean P T) (x' : On Tᶜ X') (x : On Tᶜ X) (p : IsSubbundlePair X' X) (H : SlopesLe D X' X s) :
    SlopesLe D (μ.av X') (μ.av X) s := by
  have q : IsSubbundlePair (μ.av X') (μ.av X) := ⟨μ.bdl x' p.1, μ.bdl x p.2, μ.av.mono x' x p.le⟩
  have e := evenly_off (ι := ι) (S := Tᶜ) (c := μ.cut) (by simpa using μ.on_cut) (by simpa using μ.on_cut')
  have k := μ.side (ι := ι) b T.subset_univ
  have := (e.uniform ⟨x', p.1⟩).compare (e.uniform ⟨x, p.2⟩) p.le μ.pos (μ.near x') (μ.near x) H ((hn D).step_mem q s)
    (k.hasProportionalRankAndDegree_cut (k.step D s ⟨q.1, μ.mem x', on_univ _, μ.splits x'⟩ ⟨q.2, μ.mem x, on_univ _, μ.splits x⟩ q.le)) ((hn D).le_step q s) ((hn D).step_le q s)
  rw [← hn_le, (hn D).le_iff q, (hn D).h0_step q, μ.deg_eq D x' p.1, μ.av.rk_eq x']; linarith

variable (M : ∀ A : Set Site, A.Countable → ∃ T : Set Site, T.Countable ∧ Disjoint A T ∧ Nonempty (Mean P T))
include M

theorem Base.deg_le (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) {Z} (z : Bdl Z)
    (lo : X'.tens Y ⊔ X.tens Y' ≤ Z) (hi : Z ≤ X'.tens Y ⊔ X.tens Y' ∨ Z ≤ X.tens Y ∧ SlopesLe D X' X s ∧ SlopesLe E Y' Y t) :
    letI f X Y := rk Y * deg D X + rk X * deg E Y
    deg (fun p => D p.1 + E p.2) Z - (f X' Y + f X Y' - f X' Y') ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  obtain ⟨A, a, ox', ox, oy', oy, oz⟩ := Site.exists_large ((eventually_on X').and ((eventually_on X).and ((eventually_on Y').and
    ((eventually_on Y).and (eventually_on Z)))))
  obtain ⟨T, c, d, ⟨μ⟩⟩ := M A a
  obtain ⟨T', -, d', ⟨ν⟩⟩ := M _ (a.union c)
  rw [Set.disjoint_left] at d d'
  have l : T' ⊆ (S ∩ A ∪ T)ᶜ := by grind
  have h := μ.side (ι := ι) (S := S ∩ A ∪ T) b (by simp); have k := ν.side (ι := κ) b l
  have m {X : L.Sub ι} (o : On A X) : On Tᶜ X := On.mono o d
  have n {Y : L.Sub κ} (o : On A Y) : On T'ᶜ Y := On.mono o fun _ h => d' (.inl h)
  have m' {X : L.Sub ι} (x : On S X) (o : On A X) : On (S ∩ A ∪ T) X := On.inl (On.inter x o)
  have n' {Y : L.Sub κ} (y : On Sᶜ Y) (o : On A Y) : On (S ∩ A ∪ T)ᶜ Y := On.mono (On.inter y o) (by grind)
  have gx {X : L.Sub ι} (x : On S X) (o : On A X) (b : Bdl X) :=
    And.intro (μ.bdl (m o) b) (And.intro (μ.mem (m o)) (And.intro (μ.on (m o) Set.subset_union_right (m' x o)) (μ.splits (m o))))
  have gy {Y : L.Sub κ} (y : On Sᶜ Y) (o : On A Y) (b : Bdl Y) :=
    And.intro (ν.bdl (n o) b) (And.intro (ν.mem (n o)) (And.intro (ν.on (n o) l (n' y o)) (ν.splits (n o))))
  have tA : T ⊆ Aᶜ := fun _ h a => d a h
  have tA' : T' ⊆ Aᶜ := fun _ h a => d' (.inl a) h
  have e := evenly_off (ι := ι × κ) (S := A) (c := h.cut k) (fun i => (On _).inf (On.mono (μ.on_cut _) tA) (On.mono (ν.on_cut _) tA'))
    fun i => (On _).sup (On.mono (μ.on_cut' _) tA) (On.mono (ν.on_cut' _) tA')
  have near {X : L.Sub ι} {Y : L.Sub κ} (x : On S X) (o : On A X) (y : On Sᶜ Y) (o' : On A Y) :=
    (h.near_tens k (μ.on (m o) Set.subset_union_right (m' x o)) (m' x o) (ν.on (n o') l (n' y o')) (n' y o') (μ.near (m o)) (ν.near (n o'))).symm
  have a' := gx x' ox' p.1; have a := gx x ox p.2; have c' := gy y' oy' q.1; have c := gy y oy q.2
  have la := μ.av.mono (m ox') (m ox) p.le; have lc := ν.av.mono (n oy') (n oy) q.le
  have near' := (near x' ox' y oy).sup (near x ox y' oy') (fun i => (e.even ⟨(On A).tens ox' oy, Bdl.tens p.1 q.2⟩ i).1) (fun i => (h.even_tens k a' c i).1)
    (fun i => (e.even ⟨(On A).tens ox oy', Bdl.tens p.2 q.1⟩ i).1) fun i => (h.even_tens k a c' i).1
  have u' := h.uniform_span k b ⟨a', a, la⟩ ⟨c', c, lc⟩ D E
  have u := h.uniform_span k b (.refl a) (.refl c) D E
  have r := b.rules D E (h.pair ⟨a', a, la⟩) (k.pair ⟨c', c, lc⟩)
  rw [sup_idem] at u
  have pos : ∃ᶠ i in μ.small ×ˢ ν.small, 0 < rk (h.cut k i).E :=
    (frequently_prod_and.2 ⟨μ.pos, ν.pos⟩).mono fun i m => h.rk_cut k i ▸ mul_pos m.1 m.2
  have := hi.elim (u'.compare (s := s + t) u' le_rfl pos near' near' (.self _ _ _) z (e.hasProportionalRankAndDegree_cut ⟨oz, z⟩) lo) fun ⟨hi, H, K⟩ =>
    u'.compare u (subquotient_tens_sup_tens ⟨a'.1, a.1, la⟩ ⟨c'.1, c.1, lc⟩).le pos near' (near x ox y oy)
      (r.slopes s t (μ.slopesLe b (m ox') (m ox) p H) (ν.slopesLe b (n oy') (n oy) q K)) z (e.hasProportionalRankAndDegree_cut ⟨oz, z⟩) lo hi
  rw [r.span, (b.rules D E (h.pair (.refl a')) (k.pair (.refl c))).tens, (b.rules D E (h.pair (.refl a)) (k.pair (.refl c'))).tens,
    (b.rules D E (h.pair (.refl a')) (k.pair (.refl c'))).tens, rk_tens_sup_tens ⟨_, h.on a, k.on c'⟩ ⟨_, h.on a', k.on c⟩ ⟨_, h.on a', k.on c'⟩ la lc] at this
  rw [rk_tens_sup_tens ⟨_, x, y'⟩ ⟨_, x', y⟩ ⟨_, x', y'⟩ p.le q.le]
  simpa only [Mean.deg_eq, PartialRankEmbedding.rk_eq, m ox, m ox', n oy, n oy', p.1, p.2, q.1, q.2] using this

theorem Base.rules_of_mean (D E) (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :
    Rules D E X' X Y' Y := by
  have le {X' X : L.Sub ι} {Y' Y : L.Sub κ} x' x y' y (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :=
    b.deg_le (S := S) (D := D) (E := E) (s := 0) (t := 0) M x' x y' y p q (subquotient_tens_sup_tens p q).1 le_rfl (.inl le_rfl)
  have e {X : L.Sub ι} {Y : L.Sub κ} (x : On S X) (y : On Sᶜ Y) (p : Bdl X) (q : Bdl Y) :
      deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    have h := le x x y y (.refl p) (.refl q)
    have k := le x (by simp) y (by simp) (isSubbundlePair_top p) (isSubbundlePair_top q)
    have s := deg_sup_add_inf (fun p => D p.1 + E p.2) (Bdl.left p) (Bdl.right q)
    rw [← tens] at s; rw [sup_idem] at h
    simp only [tens_top, top_tens, rk_top, deg_top, Nat.card_eq_fintype_card] at k
    simp only [deg, vol_left, vol_right, ht_left p, ht_right q, vol_add_const, Nat.card_eq_fintype_card] at h k s ⊢
    conv_lhs at s => simp only [add_comm (D _), vol_add_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith
  have span : letI f X Y := rk Y * deg D X + rk X * deg E Y
      deg (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') = f X' Y + f X Y' - f X' Y' := by
    have s := deg_sup_add_inf (fun p => D p.1 + E p.2) (Bdl.tens p.1 q.2) (Bdl.tens p.2 q.1)
    rw [← tens_inf, inf_eq_left.2 p.le, inf_eq_right.2 q.le] at s
    linarith [le x' x y' y p q, e x' y p.1 q.2, e x y' p.2 q.1, e x' y' p.1 q.1]
  exact ⟨e x y p.2 q.2, by rw [span, e x' y p.1 q.2, e x y' p.2 q.1, e x' y' p.1 q.1],
    fun s t H K Z z lo hi => span ▸ b.deg_le M x' x y' y p q z lo (.inr ⟨hi, H, K⟩)⟩

end GaussianFoundations.Roots
