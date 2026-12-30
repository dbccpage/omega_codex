import Gln.GaussianModel.RationalPoints.Construction.Family.Rank.Limits
import Gln.GaussianModel.RationalPoints.Scalars.Maps
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X X' : Type} [Variety k X] [Variety k X'] {ι κ : Type} [Finite ι] [Finite κ]
  {L L' : Lin} [Ranked L] [Module k L.M] [Linear k L] [Ranked L'] [Module k L'.M] [Linear k L'] {F G : X → L.Sub ι} {p : X}

def IsFamily (F : X → L.Sub ι) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k),
  Rational A ∧ ∀ᶠ q in general X, dist (F q) (N.scalarMap₂ (A q)) ≤ ε

def generalFibreRank (F : X → L.Sub ι) : ℝ := limUnder (general X) fun p => rk (F p)

structure GoodAt (F : X → L.Sub ι) (p : X) : Prop where
  near : ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k),
    (∀ a i, RegularAt (A · a i) p) ∧ ∀ᶠ q in near p, dist (F q) (N.scalarMap₂ (A q)) ≤ ε
  rk_eq : rk (F p) = generalFibreRank F

namespace IsFamily

theorem approxAt (h : IsFamily F) : ∀ᶠ p in general X, ApproxAt F p := by
  have (ε : ℝ) (o : ε > 0) : ∀ᶠ p in general X, ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k),
      (∀ a i, RegularAt (A · a i) p) ∧ ∀ᶠ q in near p, dist (F q) (N.scalarMap₂ (A q)) ≤ ε :=
    let ⟨κ, _, N, A, a, d⟩ := h ε o; (a.and d.near).mono fun _ h => ⟨κ, ‹_›, N, A, h⟩
  filter_upwards [eventually_all_pos this] with p h ε o
  obtain ⟨δ, l, κ, _, N, A, a, d⟩ := h ε o
  exact ⟨κ, ‹_›, N, A, a, d.mono fun _ d => d.trans l⟩

theorem rk_eq (h : IsFamily F) : ∀ᶠ p in general X, rk (F p) = generalFibreRank F := eventually_eq_limUnder (h.approxAt.mono fun _ => ApproxAt.rk_le)
theorem goodAt (h : IsFamily F) : ∀ᶠ p in general X, GoodAt F p := (h.approxAt.and h.rk_eq).mono fun _ h => ⟨h.1, h.2⟩

theorem formula (N : L.Sub κ) {A : X → Matrix ι κ k} (a : Rational A) : IsFamily fun p => N.scalarMap₂ (A p) :=
  fun _ o => ⟨κ, ‹_›, N, A, a, by simp [o.le]⟩

protected theorem const (N : L.Sub ι) : IsFamily fun _ : X => N := by classical simpa using formula (X := X) N (.const (1 : Matrix ι ι k))

protected theorem congr (h : IsFamily F) (e : ∀ᶠ p in general X, F p = G p) : IsFamily G := fun ε o =>
  let ⟨κ, _, N, A, a, d⟩ := h ε o; ⟨κ, ‹_›, N, A, a, (e.and d).mono fun _ h => h.1 ▸ h.2⟩

theorem of_near (h : ∀ ε > 0, ∃ G, IsFamily G ∧ ∀ᶠ p in general X, dist (F p) (G p) ≤ ε) : IsFamily F := fun ε o => by
  obtain ⟨G, h, e⟩ := h _ (half_pos o)
  obtain ⟨κ, _, N, A, a, d⟩ := h _ (half_pos o)
  exact ⟨κ, ‹_›, N, A, a, by filter_upwards [e, d] with q e d; grw [dist_triangle _ (G q), e, d, add_halves]⟩

protected theorem isFamily_scalarMap (h : IsFamily F) {A : X → Matrix κ ι k} (a : Rational A) : IsFamily fun p => (F p).scalarMap₂ (A p) := fun ε o =>
  let ⟨κ, _, N, _, b, d⟩ := h ε o; ⟨κ, ‹_›, N, _, a.rational_scalarComp b, d.mono fun _ d => by grw [scalarMap_scalarComp, dist_scalarMap_le, d]⟩

theorem _root_.GaussianFoundations.Points.Construction.Rational.exists_of_forms {d} {A : X → Matrix ι κ k} (a : ∀ a i, IsForm d (A · a i)) (N : L.Sub κ) :
    ∃ B, Rational B ∧ ∀ᶠ q in general X, N.scalarMap₂ (B q) = N.scalarMap₂ (A q) :=
  let ⟨p⟩ := Variety.nonempty X; let ⟨_, h, e⟩ := IsForm.exists_eq_one d p
  ⟨_, .of_forms a h (ne_zero_of_eq_one e), (h.general (ne_zero_of_eq_one e)).mono fun _ n => scalarMap_smul _ _ (inv_ne_zero n)⟩

theorem of_forms (N : L.Sub κ) {d} {A : X → Matrix ι κ k} (a : ∀ a i, IsForm d (A · a i)) : IsFamily fun p => N.scalarMap₂ (A p) :=
  let ⟨_, b, e⟩ := Rational.exists_of_forms a N; (formula N b).congr e

theorem inf_scalarKer (N : L.Sub κ) {A : X → Matrix ι κ k} (a : Rational A) : IsFamily fun p => N ⊓ scalarKer (A p) := of_near fun _ o => by
  obtain ⟨p, a⟩ := a.exists
  obtain ⟨d, b, f, n, a⟩ := exists_smul_isForm a
  obtain ⟨e, G, Z, h⟩ := exists_forms_ker o a N
  exact ⟨_, of_forms Z G.isForm_ev, by filter_upwards [h, f.general n] with q h n; rwa [scalarKer, scalarComap_smul _ _ n] at h⟩

protected theorem isFamily_scalarComap (h : IsFamily F) {A : X → Matrix ι κ k} (a : Rational A) : IsFamily fun p => (F p).scalarComap (A p) := of_near fun ε o => by
  obtain ⟨μ, _, N, B, b, d⟩ := h ε o
  refine ⟨fun p => (N.scalarMap₂ (B p)).scalarComap (A p), ?_, d.mono fun _ => (dist_kcomap_le ..).trans⟩
  refine ((inf_scalarKer (.prod ⊤ N) (a.fromCols b.neg)).isFamily_scalarMap (.const (Mat.fst.toK k))).congr (.of_forall fun p => ?_)
  ext x; simp [Sum.exists_sum, add_neg_eq_zero, eq_comm]

protected theorem map (h : IsFamily F) (f : Mat ι κ) : IsFamily fun p => (F p).map f := by simpa using h.isFamily_scalarMap (.const (f.toK k))
protected theorem comap (h : IsFamily F) (f : Mat κ ι) : IsFamily fun p => (F p).comap f := by simpa using h.isFamily_scalarComap (.const (f.toK k))

protected theorem sup (h : IsFamily F) (h' : IsFamily G) : IsFamily fun p => F p ⊔ G p := fun ε o => by
  obtain ⟨κ, _, N, A, a, d⟩ := h _ (half_pos o)
  obtain ⟨μ, _, N', B, b, e⟩ := h' _ (half_pos o)
  exact ⟨_, inferInstance, N.prod N', _, a.fromCols b, by filter_upwards [d, e] with q d e; grw [scalarMap_prod_fromCols, dist_sup_sup, d, e, add_halves]⟩

protected theorem prod {G : X → L.Sub κ} (h : IsFamily F) (h' : IsFamily G) : IsFamily fun p => (F p).prod (G p) := by
  refine ((h.map .inl).sup (h'.map .inr)).congr (.of_forall fun p => le_antisymm ?_ fun x m => ?_)
  · exact sup_le (map_le_iff.2 fun x m => by simpa) (map_le_iff.2 fun x m => by simpa)
  · exact mem_sup.2 ⟨_, ⟨_, m.1, rfl⟩, _, ⟨_, m.2, rfl⟩, by ext (_ | _) <;> simp⟩

protected theorem inf (h : IsFamily F) (h' : IsFamily G) : IsFamily fun p => F p ⊓ G p :=
  ((h.prod h').comap (.pair 1 1)).congr (.of_forall fun _ => by ext; simp)

protected theorem finsetInf {β : Type*} {s : Finset β} {F : β → X → L.Sub ι} (h : ∀ b ∈ s, IsFamily (F b)) : IsFamily fun p => s.inf (F · p) := by
  induction s using Finset.cons_induction with
  | empty => exact .const ⊤
  | cons b s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.inf_cons] using h.1.inf (ih h.2)

protected theorem finsetSup {β : Type*} {s : Finset β} {F : β → X → L.Sub ι} (h : ∀ b ∈ s, IsFamily (F b)) : IsFamily fun p => s.sup (F · p) := by
  induction s using Finset.cons_induction with
  | empty => exact .const ⊥
  | cons b s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (ih h.2)

protected theorem inter {F : κ → X → L.Sub ι} (h : ∀ a, IsFamily (F a)) : IsFamily fun p => inter (F · p) := .finsetInf fun a _ => h a
protected theorem pi {F : κ → X → L.Sub ι} (h : ∀ a, IsFamily (F a)) : IsFamily fun p => Lin.Sub.pi (F · p) := .inter fun a => (h a).comap _

protected theorem sigma {ι : κ → Type} [∀ a, Finite (ι a)] {F : ∀ a, X → L.Sub (ι a)} (h : ∀ a, IsFamily (F a)) : IsFamily fun p => sigma (F · p) :=
  .inter fun a => (h a).comap _

protected theorem reindex (h : IsFamily F) (e : ι ≃ κ) : IsFamily fun p => (F p).reindex e := h.comap _
protected theorem left (h : IsFamily F) : IsFamily fun p => (F p).left κ := .inter fun _ => h.comap _
protected theorem right (h : IsFamily F) : IsFamily fun p => (F p).right κ := .pi fun _ => h
protected theorem pow {F : X → L.Sub Unit} (h : IsFamily F) : IsFamily fun p => (F p).pow κ := .inter fun _ => h.comap _
protected theorem tens {G : X → L.Sub κ} (h : IsFamily F) (h' : IsFamily G) : IsFamily fun p => (F p).tens (G p) := h.left.inf h'.right

protected theorem comp (h : IsFamily F) {φ : X' → X} (m : Morphism φ) (s : φ.Surjective) : IsFamily fun p => F (φ p) := fun ε o =>
  let ⟨κ, _, N, _, a, d⟩ := h ε o; ⟨κ, ‹_›, N, _, a.comp m s, (m.general s).eventually d⟩

theorem exists_mem (h : IsFamily F) {P : Class L} [P.HasScalars k] (m : ∀ᶠ p in general X, P (F p)) {ε : ℝ} (pos : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (N : L.Sub κ) (A : X → Matrix ι κ k), P N ∧ Rational A ∧ ∀ᶠ q in general X, dist (F q) (N.scalarMap₂ (A q)) ≤ ε := by
  have o : 0 < ε / 14 := by positivity
  obtain ⟨κ, _, N, A, a, d⟩ := h _ o
  obtain ⟨p, a⟩ := a.exists
  obtain ⟨_, b, f, n, a⟩ := exists_smul_isForm a
  obtain ⟨_, G, Z, c, l⟩ := exists_forms_mem (P := P) (F := F) (N := N) (r := generalFibreRank F) o a (by
    filter_upwards [m, h.rk_eq, d, f.general n] with q m e d n using ⟨m, e, by rwa [scalarMap_smul _ _ n]⟩)
  obtain ⟨B, b, e⟩ := Rational.exists_of_forms G.isForm_ev Z
  exact ⟨_, inferInstance, Z, B, c, b, by filter_upwards [l, e] with q l e; rw [e]; linarith⟩

theorem image (h : IsFamily F) {P : Class L} [P.HasScalars k] (m : ∀ᶠ p in general X, P (F p))
    (φ : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) (K : ℝ) (lip : ∀ N N' : L.Sub ι, P N → P N' → dist (φ N) (φ N') ≤ K * dist N N')
    (e : ∀ {κ : Type} [Finite κ] (f : Matrix ι κ k) N, P N → φ (N.scalarMap₂ f) = (φ N).scalarMap₂ f) : IsFamily fun p => φ (F p) := fun ε o => by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt o |K|
  obtain ⟨κ, _, N, A, c, a, d⟩ := h.exists_mem m o
  refine ⟨κ, ‹_›, φ N, A, a, ?_⟩
  filter_upwards [m, d] with q m d
  grw [← e _ _ c, lip _ _ m (P.kmap c), le_abs_self K, d, l]

theorem pemb (h : IsFamily F) {P : Class L} [P.HasScalars k] (m : ∀ᶠ p in general X, P (F p)) (φ : PartialRankEmbedding P L') [φ.KeepsScalars k] :
    IsFamily fun p => φ (F p) := h.image m (φ ·) 1 (by simp +contextual) (by simp +contextual)

end IsFamily

theorem ApproxAt.isFamily (h : ApproxAt F p) : IsFamily F := fun ε o =>
  let ⟨κ, _, N, A, a, d⟩ := h ε o; ⟨κ, ‹_›, N, A, .of_regularAt a, d.general_of_near⟩

namespace GoodAt

theorem isFamily (h : GoodAt F p) : IsFamily F := ApproxAt.isFamily h.near

protected theorem const (N : L.Sub ι) : GoodAt (fun _ => N) p := by
  classical exact ⟨fun _ o => ⟨ι, ‹_›, N, fun _ => 1, fun _ _ => .const _, by simp [o.le]⟩, tendsto_const_nhds.limUnder_eq.symm⟩

protected theorem comp {φ : X' → X} {z} (h : GoodAt F (φ z)) (m : Morphism φ) : GoodAt (fun q => F (φ q)) z := by
  have c := ApproxAt.comp h.near m
  refine ⟨c, le_antisymm ((c.rk_le.and c.isFamily.rk_eq).exists.elim fun _ h => h.1.trans h.2.le) (le_of_forall_pos_le_add fun ε o => ?_)⟩
  obtain ⟨κ, _, N, A, a, d⟩ := h.near _ (half_pos o)
  replace d := d.mono fun _ d => abs_le.1 ((abs_rk_sub_le ..).trans d)
  obtain ⟨q, e, b, -, l⟩ := (c.isFamily.rk_eq.and ((m.near z).eventually
    ((eventually_all.2 fun i => eventually_all.2 fun j => (a i j).near).and d)).general_of_near).exists
  obtain ⟨q', g, e', l', -⟩ := ((rk_le_general (A := A) b N).and (h.isFamily.rk_eq.and d.general_of_near)).exists
  linarith [h.rk_eq]

theorem excess_scalarMap_le_of_dense {G : X → L.Sub κ} {A : X → Matrix κ ι k} {r : ℝ} (h : GoodAt F p) (h' : GoodAt G p) (a : ∀ a i, RegularAt (A · a i) p)
    (l : ∃ᶠ q in general X, exc ((F q).scalarMap₂ (A q)) (G q) ≤ r) : exc ((F p).scalarMap₂ (A p)) (G p) ≤ r := by
  refine le_of_forall_pos_le_add fun ε o => ?_
  obtain ⟨_, _, N, B, b, d⟩ := ApproxAt.approxAt_scalarMap h.near a (ε / 4) (by positivity)
  obtain ⟨_, _, N', C, c, e⟩ := h'.near (ε / 4) (by positivity)
  refine (zDense_of_frequently (l.and_eventually (h'.isFamily.rk_eq.and (d.and e).general_of_near))).excess_le_add_of_approx (F := fun q => (F q).scalarMap₂ (A q))
    b c d.self_of_near e.self_of_near fun q ⟨l, g, d, e⟩ => ⟨?_, ?_, g.trans h'.rk_eq.symm, l⟩ <;> grw [excess_le_dist₂, dist_comm] <;> assumption

theorem excess_le_of_zariskiDense {G : X → L.Sub ι} {N : L.Sub κ} {A : X → Matrix ι κ k} {r : ℝ} (h : GoodAt G p) (a : ∀ a i, RegularAt (A · a i) p)
    (d : ZDense {q | GoodAt G q ∧ exc (N.scalarMap₂ (A q)) (G q) ≤ r}) : exc (N.scalarMap₂ (A p)) (G p) ≤ r := by
  refine le_of_forall_pos_le_add fun ε o => ?_
  replace o : 0 < ε / 4 := by positivity
  obtain ⟨_, _, N', B, b, e⟩ := h.near _ o
  refine (d.regular b).excess_le_add_of_approx (F := fun q => N.scalarMap₂ (A q)) (N := N) a b (by simpa using o.le) e.self_of_near fun q ⟨⟨g, l⟩, b⟩ =>
    ⟨by simpa using o.le, (GoodAt.const N').excess_scalarMap_le_of_dense g b (e.general_of_near.frequently.mono fun _ e => ?_), g.rk_eq.trans h.rk_eq.symm, l⟩
  grw [excess_le_dist₂, dist_comm, e]

end GoodAt

theorem IsFamily.exists_dense (h : IsFamily G) : ∃ S ∈ general X, ∀ {κ : Type} [Finite κ] (N : L.Sub κ) (A : X → Matrix ι κ k) (r : ℝ), Rational A →
    ZDense {q ∈ S | exc (N.scalarMap₂ (A q)) (G q) ≤ r} → ∀ᶠ q in general X, exc (N.scalarMap₂ (A q)) (G q) ≤ r :=
  ⟨_, h.goodAt, fun _ _ _ a d => (h.goodAt.and a).mono fun _ h => h.1.excess_le_of_zariskiDense h.2 d⟩

end GaussianFoundations.Points.Construction
