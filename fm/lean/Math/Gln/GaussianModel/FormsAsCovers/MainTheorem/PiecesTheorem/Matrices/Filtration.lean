import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.LinearSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.HallNearlyInvariantSubspace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.ShallowSubmodules

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels FormsAsCovers.Powers Filter Topology Lin.Sub FormsAsCovers.Summit.Closed
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)
open Grand (Arith)
open Grand.Volume (Exact)

theorem words_mono {K : Type} [OpField K] (G : Set K) : Monotone (words G) := monotone_nat_of_le_succ fun _ _ m => .inl (.inl m)

theorem words_map {K F : Type} [OpField K] [OpField F] (φ : K →ₒ F) {G G'} (h : Set.MapsTo φ G G') (m) : Set.MapsTo φ (words G m) (words G' m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
  rintro _ ((k | ⟨a, i, b, j, rfl⟩) | ⟨a, i, b, j, rfl⟩)
  exacts [.inl (.inl (ih k)), .inl (.inr ⟨_, ih i, _, ih j, (map_sub ..).symm⟩), .inr ⟨_, ih i, _, ih j, (map_mul ..).symm⟩]

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {ι J : Type} [Countable J]

structure Holds {K : Lin} [Tensor K] [Complete K] [Products K] (M : Kron K ι) (d : Op K) (Γ : AddSubgroup (Op K)) : Prop where
  le : Γ ≤ M.ring.toAddSubgroup
  one : 1 ∈ Γ
  mem : M.p ∈ Γ ∧ M.q ∈ Γ ∧ d ∈ Γ ∧ ∀ i, M.letter i ∈ Γ
  lies : Lies (M.sites ∪ M.spare) d
  const : ∃ (k : SubField K) (_ : Exact k), ∀ a ∈ Γ, ∀ b : Op K, k b.graph → Lies M.sitesᶜ b → a * b ∈ Γ ∧ b * a ∈ Γ
  spans {T} : T.Countable → Disjoint (M.sites ∪ M.spare) T → ∀ X Y, On (M.sites ∪ T) X → On (M.sites ∪ T) Y → (∀ a ∈ off Γ T, img a X ≤ Y) → ∀ a ∈ off (L := K) M.ring T, img a X ≤ Y

def lowest {K : Lin} [Tensor K] [Complete K] [Products K] (U : Set Site) (S : Set (Op K)) (k : SubField K) : AddSubgroup (Op K) :=
  .closure {x | ∃ a ∈ S, ∃ b c : Op K, (k b.graph ∧ Lies Uᶜ b) ∧ (k c.graph ∧ Lies Uᶜ c) ∧ b * a * c = x}

def Spanning {B : Ground} {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} (V : Tuple A) (S : Set (Op A.L)) : Prop := ∃ N : Submonoid (Op A.L),
  (∀ ⦃T Z⦄, T.Countable → Disjoint B.sites T → (∀ a ∈ off (L := A.L) N T, Keeps a Z) → ∀ a ∈ V.ops, Lies Tᶜ a → Keeps a Z) ∧ ↑N ⊆ (Submonoid.closure V.ops : Set (Op A.L)) ∧
  (∀ g : Laurent.Sym, (∀ s ∈ B.rows, g s = s) → ∀ a ∈ N, g • a ∈ N) ∧
  ∀ ⦃T⦄, T.Countable → Disjoint B.sites T → ∀ X Y, On (B.rows ∪ T) X → On (B.rows ∪ T) Y → (∀ a ∈ off S T, img a X ≤ Y) → ∀ a ∈ off (L := A.L) N T, img a X ≤ Y

set_option maxHeartbeats 600000 in
theorem holds {B : Ground} {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {V : Tuple A} (E : Frame V) (a : ι → Op A.L) (mem) (k : SubField E.L) [Exact k] {S} (sub : S ⊆ V.ops)
    (has : 1 ∈ S ∧ (∀ b, E.row b ∈ S) ∧ V.d ∈ S ∧ ∀ i, a i ∈ S) (spans : Spanning V S) : Holds (E.withLetters a mem) (E.val V.d) (lowest B.rows (E.val '' S) k) := by
  have one : k (1 : Op E.L).graph ∧ Lies B.rowsᶜ (1 : Op E.L) := ⟨(Grand.Volume.const_iff k).2 ⟨1, map_one _⟩, .of_fixed smul_one⟩
  have mul {b c : Op E.L} (p : k b.graph ∧ Lies B.rowsᶜ b) (q : k c.graph ∧ Lies B.rowsᶜ c) : k (b * c).graph ∧ Lies B.rowsᶜ (b * c) :=
    ⟨Op.graph_mul ▸ Class.relComp _ p.1 q.1, (lying _ _).mul_mem p.2 q.2⟩
  have val {a} (m : a ∈ S) : E.val a ∈ lowest B.rows (E.val '' S) k := AddSubgroup.subset_closure ⟨_, ⟨a, m, rfl⟩, 1, 1, one, one, by simp⟩
  refine ⟨(AddSubgroup.closure_le _).2 ?_, Set.mem_of_eq_of_mem ((up E.j).injective (by rw [E.up_val (sub has.1), _root_.map_one])) (val has.1),
    ⟨val (has.2.1 _), val (has.2.1 _), val has.2.2.1, (val <| has.2.2.2 ·)⟩, E.lies_val V.d_mem V.d_lies, ⟨k, ‹_›, fun x m b p q => ?_⟩, fun {T} c d X Y x y le b m => ?_⟩
  · rintro _ ⟨_, ⟨a, m, rfl⟩, b, c, p, q, rfl⟩; exact E.mod.ring.mul_mem (mul_mem (E.mod.mem_of_lies p.2) (E.val_mem (sub m))) (E.mod.mem_of_lies q.2)
  · refine (AddSubgroup.closure_le ((lowest B.rows (E.val '' S) k).comap (.mulRight b) ⊓ (lowest B.rows (E.val '' S) k).comap (.mulLeft b))).2 ?_ m
    rintro _ ⟨a, m, u, v, i, j, rfl⟩
    exact ⟨AddSubgroup.subset_closure ⟨a, m, u, _, i, mul j ⟨p, q⟩, (mul_assoc ..).symm⟩, AddSubgroup.subset_closure ⟨a, m, _, v, mul ⟨p, q⟩ i, j, by simp [mul_assoc]⟩⟩
  obtain ⟨N, ops, small, copy, all⟩ := spans
  obtain ⟨Z, e⟩ := exists_greatest (off (up E.j ⁻¹' N) T) Y
  have few := (B.countable.mono Set.subset_union_left).union c
  have on : On (B.rows ∪ T) Z := (on_iff few).2 fun g f => eq_of_le_of_rk_le ((e _).2 fun a m => by
    have back (s) (m : s ∈ B.rows ∪ T) : g⁻¹ s = s := (Equiv.symm_apply_eq _).2 (f s m).symm
    rw [← smul_inv_smul (show Laurent.Sym from g) a, img_smul, ← (on_iff few).1 y g f]
    exact (perm g).mono ((e _).1 le_rfl _ ⟨Set.mem_of_eq_of_mem (s := N) (map_smul (up E.j) _ a) (copy _ (back · <| .inl ·) _ m.1),
      (Lies.image m.2 g⁻¹).mono (by rintro _ ⟨s, n, rfl⟩ m; exact n (g⁻¹.injective (back _ (.inr m)) ▸ m))⟩)) (by simp)
  grw [(e X).2 fun a m => E.j.le_iff.1 (img_up.ge.trans (all c d _ _ (E.j.on x) (E.j.on y)
    (fun a m => by rw [← E.up_val (sub m.1), img_up]; exact E.j.le_iff.2 (le _ ⟨val m.1, E.lies_val (sub m.1) m.2⟩)) _ ⟨m.1, (up E.j).lies_iff.2 m.2⟩))]
  have keeps (a) (m : a ∈ off (L := A.L) N T) : Keeps a (E.j Z) := by
    obtain ⟨a, rfl⟩ : ∃ b, up E.j b = a := Submonoid.closure_le (S := (up E.j).toRingHom.range.toSubmonoid) |>.2 (fun _ m => ⟨_, E.up_val m⟩) (small m.1)
    have k : Keeps a Z := (e _).2 fun b n => img_mul.ge.trans <|
      (e _).1 le_rfl _ ⟨by rw [Set.mem_preimage, map_mul]; exact N.mul_mem n.1 m.1, (lying _ _).mul_mem n.2 ((up E.j).lies_iff.1 m.2)⟩
    exact k.up E.j
  exact ((isModuleOn_iff (E := E) (a := a) (mem := mem) |>.2 ⟨c, d, E.j.on on, ops c d keeps⟩).3 b m).trans
    (img_one.ge.trans ((e _).1 le_rfl 1 ⟨by simp, .of_fixed smul_one⟩))

theorem Holds.round {K : Lin} [Tensor K] [Complete K] [Products K] {M : Kron K ι} {d Γ T δ} (h : Holds M d Γ) (p : 0 < δ) (c : T.Countable) (apart : Disjoint (M.sites ∪ M.spare) T) (X) :
    ∃ a ∈ off (L := K) Γ T, ∃ Z, (∀ b ∈ off M.ring T, Keeps b Z) ∧ dist Z X ≤ exc (img a X) X + δ :=
  let ⟨k, _, const⟩ := h.const; exists_rounding k M.toMod c const (h.spans c apart) X p

def spanned {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) (𝒮 : Ultrafilter J) [Unbounded (𝒮 : Filter J)]
    (S : Set Site) (w : ℝ) : Set (Op (h.seqs 𝒮).lin) := {a | Lies Sᶜ a ∧ ∃ x, up (h.seqs 𝒮).incl a = ultraproductOpHom 𝒮 x ∧ ∀ᶠ j in 𝒮, Spanned k σ w ![x j]}

theorem exists_graded (G : ℝ → ℕ) : ∃ H, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) (𝒮 : Ultrafilter J)
    [Unbounded (𝒮 : Filter J)] {M : Kron (h.seqs 𝒮).lin ι} {d Γ}, Holds M d Γ → ∀ w > (0 : ℝ), (∀ a ∈ Γ, ∀ ε > 0, h.Low 𝒮 (G ε * w) ε (up (h.seqs 𝒮).incl a).graph) →
      ∃ R, (∀ m, R m ⊆ words (Γ ∪ spanned h 𝒮 M.sites ((m : ℕ) * w)) m) ∧ Graded h 𝒮 M.sites R w H ∧ ∀ δ > 0, Filtered M d R δ := by
  let H : ℕ → ℝ → ℕ := Nat.rec G fun m H ε => H ε ⊔ H (ε / 2) ⊔ ⌈(m + 1) / min (ε / 28) (1 / 2) ^ 2⌉₊
  refine ⟨fun m ε => H m ε ⊔ (m + 1), fun {Ω} _ _ _ k _ σ h 𝒮 _ M d Γ holds w pos low => ?_⟩
  let R (m : ℕ) := {a ∈ words (Γ ∪ spanned h 𝒮 M.sites (m * w)) m | a ∈ M.ring ∧ ∀ ε > (0 : ℝ), h.Low 𝒮 ((Nat.cast (H m ε) : ℝ) * w) ε (up (h.seqs 𝒮).incl a).graph}
  have le {a b : ℕ} (l : a ≤ b) : a * w ≤ b * w := by gcongr
  have more {m : ℕ} {a} (x : a ∈ R m) : a ∈ words (Γ ∪ spanned h 𝒮 M.sites ((m + 1 : ℕ) * w)) m :=
    words_map (.id _) (fun _ => .imp_right (.imp_right (.imp fun _ => .imp_right (·.mono fun _ s => s.mono (le m.le_succ))))) m x.1
  have mono : Monotone R := monotone_nat_of_le_succ fun m a x => ⟨words_mono _ m.le_succ (more x), x.2.1, fun ε p => (x.2.2 ε p).mono le_rfl (le (le_sup_of_le_left le_sup_left))⟩
  have zero {a} (m : a ∈ Γ) : a ∈ R 0 := ⟨.inl m, holds.le m, low a m⟩
  refine ⟨R, fun _ _ => And.left, ⟨pos, fun m ε p => ?_, fun {m a x} o e s ε p _ _ => ?_⟩, fun δ p => ⟨mono, fun _ _ m => m.2.1, zero holds.one, zero holds.mem.1, zero holds.mem.2.1,
    ⟨zero holds.mem.2.2.1, holds.lies⟩, (zero <| holds.mem.2.2.2 ·), fun {m a b} x y => ?_, fun c apart X => (holds.round p c apart X).imp fun _ => .imp_left (.imp_left zero)⟩⟩
  · rw [← graph_ofFEmb]; exact (m.2.2 ε p).mono le_rfl (le le_sup_left)
  · refine ⟨1, .of_fixed smul_one, by simp [p.le], ⟨1, mono (Nat.zero_le _) (zero holds.one), by simp [p.le]⟩, a,
      mono (a := m + 1) le_sup_right ⟨words_mono _ (Nat.zero_le _) (.inr ⟨o, x, e, s.mono fun _ s => s.1.mono (le m.le_succ)⟩), M.mem_of_lies o, fun ε p => ?_⟩, by simp [p.le]⟩
    have big : 0 < (m + 1) / min (ε / 28) (1 / 2) ^ 2 * w := by positivity
    rw [e]
    exact (IsGeneric.Low.low_graph_ultraproductOpHom (γ := min (ε / 28) (1 / 2)) big (by positivity) (by grw [min_le_right]; norm_num) (s.mono fun j ⟨⟨X, S, _, size, r, one, mem⟩, _⟩ =>
      ⟨X, S, (size.le big.le).trans (by field_simp; simp), r, one, _, mem 0, by simp [sq_nonneg]⟩)).mono (by grw [min_le_left]; linarith)
        (le_trans (by grw [← Nat.le_ceil]) (le le_sup_right))
  refine ⟨⟨.inl (.inr ⟨a, more x, b, more y, rfl⟩), sub_mem x.2.1 y.2.1, ?_⟩, .inr ⟨a, more x, b, more y, rfl⟩, mul_mem x.2.1 y.2.1, ?_⟩ <;> intro ε p <;>
    have u := x.2.2 _ (half_pos p) <;> have v := y.2.2 _ (half_pos p) <;> refine .mono (add_halves ε).le (le (le_sup_of_le_left le_sup_right)) ?_
  exacts [by rw [map_sub]; exact u.sub v, by rw [map_mul]; exact u.mul v]

theorem exists_depth (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {θ : ℝ} (pos : 0 < θ) : ∃ γ > 0, ∀ ζ > 0, ∃ c, ∀ (F : CoverField L) [IsCover F] (S T : Set Site) (G : ℝ → ℕ),
    ∃ B : ℕ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] (_ : Emb k₀ k.lin) {σ : SitedFieldEmbedding F.Sq Ω} {h : IsGeneric k σ} {𝒮 : Ultrafilter J}
      [Unbounded (𝒮 : Filter J)] {M : Kron (h.seqs 𝒮).lin ι} {d Γ} {w : ℝ}, M.sites = S → M.spare = T → Holds M d Γ → 0 < w →
      (∀ ε > (0 : ℝ), ∃ g : ℕ, (ε⁻¹ ≤ B → g ≤ G ε) ∧ ∀ a ∈ Γ, h.Low 𝒮 (g * w) ε (up (h.seqs 𝒮).incl a).graph) →
        ∃ b ≤ B, ∃ R ⊆ words (Γ ∪ spanned h 𝒮 M.sites (b * w)) b, ∀ U P, IsModuleOn M U P → Reduces M d R c θ γ ζ (1 / (b + 1)) U P := by
  refine (exists_degree (L := L) k₀ ι pos).imp fun γ => .imp_right fun all ζ p => (all ζ p).imp fun c all F _ S T G => ?_
  by_contra! bad
  choose Ω _ _ _ k _ hard σ h 𝒮 _ M d Γ w sites spare holds pos low bad using bad
  choose! g small low using low
  obtain ⟨H, graded⟩ := exists_graded (F := F) (ι := ι) (J := J) fun ε => G ε ⊔ (Finset.range ⌈ε⁻¹⌉₊).sup (g · ε)
  obtain ⟨B, all⟩ := all F J S T H
  obtain ⟨R, sub, x, y⟩ := graded (h B) (𝒮 B) (holds B) _ (pos B) fun a m ε p => (low B ε p a m).mono le_rfl <| mul_le_mul_of_nonneg_right (Nat.cast_le.2 <| (le_or_gt ε⁻¹ B).elim
    (fun l => le_sup_of_le_left (small B ε p l)) fun l => le_sup_of_le_right (Finset.le_sup (f := (g · ε)) (Finset.mem_range.2 (Nat.lt_ceil.2 l)))) (pos B).le
  obtain ⟨U, P, m, n⟩ := bad B B le_rfl _ (sub B)
  exact n (all (hard B) (sites B) (spare B) (y _ (by positivity)) (sites B ▸ x) U P m)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω} {h : IsGeneric k σ} {𝒮 : Ultrafilter J} [Unbounded (𝒮 : Filter J)] {T δ ε r : ℝ}

theorem graph_left {K : Lin} {x c w : Op K} (fix : w * c * x = x) : (w * c).graph.relComp (c.graph.relSymm.relComp (c * x).graph) = x.graph := Lin.Sub.ext fun v => by
  have k (v) : w (c (x v)) = x v := by simpa using congr($fix v)
  rw [mem_iff_rel, mem_iff_rel]
  simp; exact ⟨by grind, fun e => ⟨fun _ => x (v (.inl ())), ⟨fun _ => _, rfl, rfl⟩, (k _).trans e⟩⟩

theorem graph_right {K : Lin} {x c w : Op K} (fix : x * (w * c) = x) (comm : c * w = w * c) : ((x * c).graph.relComp c.graph.relSymm).relComp (w * c).graph = x.graph := Lin.Sub.ext fun v => by
  have k (v) : x (w (c v)) = x v := by simpa using congr($fix v)
  have l (v) : c (w v) = w (c v) := by simpa using congr($comm v)
  rw [mem_iff_rel, mem_iff_rel]
  simp; exact ⟨by grind, fun e => ⟨fun _ => w (c (v (.inl ()))), rfl, fun _ => w (v (.inl ())), l _, by rw [l, k, e]⟩⟩

theorem low_left {x c w : Op (Maass.FieldUltrapower 𝒮 Ω)} (a : h.Low 𝒮 T δ c.graph) (b : h.Low 𝒮 T ε (c * x).graph) (one : h.Low 𝒮 T r (w * c).graph) (fix : w * c * x = x) :
    h.Low 𝒮 T (δ + ε + r) x.graph := by
  exact graph_left fix ▸ ((b.relComp (S := c.graph.relSymm) (a.comap _)).relComp one).mono (by linarith) le_rfl

theorem low_ratio {y q : Op (Maass.FieldUltrapower 𝒮 Ω)} (a : h.Low 𝒮 T δ q.graph) (b : h.Low 𝒮 T ε (y * q).graph) (l : δ + ε + (1 - ‖q‖) < r) : h.Low 𝒮 T r y.graph := by
  have e : (y * q).graph.relComp q.graph.relSymm = y.graph ⊓ q.range.comap .fst := Lin.Sub.ext fun x => by
    rw [mem_inf, mem_iff_rel, mem_iff_rel]
    simp; exact ⟨by grind, fun ⟨_, a, _⟩ => ⟨fun _ => a, by grind⟩⟩
  refine (IsGeneric.Low.relComp (R := q.graph.relSymm) (a.comap _) b).near (lt_of_le_of_lt (add_le_add le_rfl ?_) l)
  nth_rw 1 [e]; nth_rw 2 [← inf_top_eq y.graph]
  grw [dist_inf_inf, ← comap_top (.fst : Mat (Unit ⊕ Unit) Unit), dist_comap_le]; simp [dist_eq_rk, Op.rk_range]

end FormsAsCovers.Summit.Prime.Yoneda
