import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandGroundField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.DestabilisingCell
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] [W : Wild k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {S T U : Set Site} {e : Site ↪ Site} {x : Op L} {g h : Laurent.Sym}

theorem exists_extension {f : Site → Site} (c : S.Countable) (i : S.InjOn f) : ∃ g : Laurent.Sym, ∀ s ∈ S, g s = f s :=
  (Cardinal.extend_function_of_lt ⟨_, i.injective⟩ (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩).imp fun _ h s m => h ⟨s, m⟩

def shift (e : Site ↪ Site) : Op L →+* Op L := Op.mapHom (TestsBoundedBy.move e).toHom

theorem shift_eq (l : Lies S x) (h : ∀ s ∈ S, g s = e s) : shift e x = g • x := Op.graph_inj.1 (by simp [shift, TestsBoundedBy.move_eq (Op.lies_iff.1 l) h])

theorem smul_shift (H : ∀ s, h (e s) = e (g s)) : h • shift e x = shift e (g • x) := Op.graph_inj.1 (by simpa [shift] using TestsBoundedBy.perm_move (on_univ x.graph) fun s _ => H s)

@[simp] theorem norm_shift : ‖shift e x‖ = ‖x‖ := by simp [← Op.rk_range, shift]

theorem lies_shift (l : Lies S x) : Lies (e '' S) (shift e x) :=
  let ⟨_, sub, c, l⟩ := l.exists_countable; let ⟨g, h⟩ := exists_extension c e.injective.injOn
  shift_eq l h ▸ (l.image g).mono ((Set.image_congr h).subset.trans (Set.image_mono sub))

theorem exists_rescaled {X Y : L.Sub Unit} (x : On (.range odd ∪ even '' T) X) (y : On (.range odd ∪ even '' T) Y) (t : T.Countable) (le : X ≤ Y) (pos : 0 < exc Y X) :
    ∃ U, U.Countable ∧ T ⊆ U ∧ ∀ {A : Type} [Ring A] (ρ : A →+* Op L), (∀ a, Lies (even '' (U \ T))ᶜ (ρ a) ∧ Keeps (ρ a) X ∧ Keeps (ρ a) Y) → ∃ ρ' : A →+* Op L,
      (∀ a, exc (img (ρ a) Y) X = exc Y X * ‖ρ' a‖) ∧ (∀ a, Lies (even '' Uᶜ) (ρ a) → ρ' a = ρ a) ∧
        (∃ u v : Fin ⌈(exc Y X)⁻¹⌉₊ → Op L, (∀ l, Lies (.range odd ∪ even '' U) (u l) ∧ Lies (.range odd ∪ even '' U) (v l)) ∧ ∀ a, ρ' a = ∑ l, u l * ρ a * v l) ∧
        ∀ (g : Laurent.Sym) a b, (∀ s ∈ U, g s = s) → ρ b = spare g • ρ a → ρ' b = spare g • ρ' a := by
  obtain ⟨F, -, step, odd'⟩ := exists_odd_grading (A := {a | Keeps a X ∧ Keeps a Y}) (X := fun l => if l = 0 then ⊥ else if l = 1 then X else Y) (n := 2) (P := Y)
    (S := even '' T) (monotone_nat_of_le_succ (by rintro (_ | _ | _) <;> simp [le])) rfl (by grind) (fun _ => by split_ifs; exacts [Class.bot _, x, y])
    fun _ _ m => by split_ifs; exacts [img_bot.le, m.1, m.2]
  have block {a} (m : Keeps a X ∧ Keeps a Y) : ‖F.e 1 * a * F.e 1‖ = exc (img a Y) X := by simpa [step] using F.norm_block (i := 1) m
  have size : ‖F.e 1‖ = exc Y X := by simpa using block (a := 1) (by simp [Keeps])
  have l := Nat.le_ceil (exc Y X)⁻¹
  generalize ⌈(exc Y X)⁻¹⌉₊ = n at l
  rw [inv_le_iff_one_le_mul₀ pos] at l
  obtain ⟨q, i, rank⟩ := exists_idempotent (Op L) (r := (n * exc Y X)⁻¹) (by positivity) (inv_le_one_of_one_le₀ l)
  obtain ⟨g, -, off⟩ := Near.Diagonal.exists_move Set.countable_empty t (by simp) (Nominal.lies q)
  obtain ⟨V, sub, v, off⟩ := off.exists_countable
  obtain ⟨q, i, rank, off⟩ : ∃ q : Op L, q * q = q ∧ ‖q‖ = (n * exc Y X)⁻¹ ∧ Lies (even '' V) q := ⟨shift even (g • q), by rw [← map_mul, ← smul_mul', i], by simpa using rank, lies_shift off⟩
  have ap : F.e 1 ⫫ q := (odd' 1).apart off (by simp [Set.disjoint_right]; grind)
  have idem : F.e 1 * q * (F.e 1 * q) = F.e 1 * q := by rw [ap.commute.symm.mul_mul_mul_comm, F.e_idem, i]
  have one : n * ‖F.e 1 * q‖ = 1 := by rw [ap.rank_mul, size, rank, ← mul_assoc, mul_inv_cancel₀ (by positivity)]
  have lies : Lies (.range odd ∪ even '' (T ∪ V)) (F.e 1 * q) := Near.Diagonal.lies_mul ((odd' 1).mono (by gcongr; simp)) (off.mono (by grind))
  obtain ⟨A, o⟩ : ∃ A : Near.Cells.Copies n (F.e 1 * q), Lies (.range odd ∪ even '' (T ∪ V)) (A.a, A.b) := by
    obtain ⟨A, -⟩ := Near.Cells.exists_copies idem one.le Set.countable_empty (by simpa using Nominal.lies _)
    obtain ⟨S, sub, c, l⟩ := lies.exists_countable
    obtain ⟨g, f, o⟩ := exists_odd (A.a, A.b) c
    exact ⟨⟨g • A.a, g • A.b, fun _ _ => by simp only [Pi.smul_apply, ← smul_mul', A.mul, smul_ite, l.fixed f, smul_zero]⟩, o.mono (Set.union_subset Set.subset_union_left sub)⟩
  have full : A.sum A (F.e 1 * q) = 1 := (isUnit_iff_rank.2 ((A.rank_sum A idem idem).trans one)).mul_left_cancel ((A.sum_mul_sum A A idem).trans (by rw [idem, mul_one]))
  refine ⟨T ∪ V, t.union v, by simp, fun ρ h => ?_⟩
  have ap' (a) : ρ a ⫫ q := (h a).1.apart off (disjoint_compl_left.mono_right (Set.image_mono (show V ⊆ (T ∪ V) \ T from fun _ m => ⟨.inr m, sub m⟩)))
  have eq (a) : F.e 1 * q * ρ a * (F.e 1 * q) = F.e 1 * ρ a * F.e 1 * q := by rw [(ap' a).commute.symm.right_comm, ap.commute.symm.mul_mul_mul_comm, i]
  have left (a) : F.e 1 * q * (F.e 1 * q * ρ a * (F.e 1 * q)) = F.e 1 * q * ρ a * (F.e 1 * q) := by rw [← mul_assoc, ← mul_assoc _ _ (ρ a), idem]
  refine ⟨.mk' ⟨⟨fun a => A.sum A (F.e 1 * q * ρ a * (F.e 1 * q)), by simpa [idem]⟩, fun a b => ?_⟩ (by simp [mul_add, add_mul]), fun a => ?_, fun a l => ?_,
    ⟨(A.a · * (F.e 1 * q)), (F.e 1 * q * A.b ·), fun l => ⟨Near.Diagonal.lies_mul ((lies_prod.1 o).1.apply l) lies, Near.Diagonal.lies_mul lies ((lies_prod.1 o).2.apply l)⟩,
      fun a => show A.sum A _ = _ by simp only [Near.Cells.Copies.sum_apply, mul_assoc]⟩, fun g a b f e => ?_⟩
  · change A.sum A _ = A.sum A _ * A.sum A _
    rw [A.sum_mul_sum A A (left b)]; refine congrArg (A.sum A) ?_
    rw [eq, eq, eq, ((ap.mul (ap' b)).mul ap).commute.symm.mul_mul_mul_comm, i, ← F.e_mul_gr, map_mul, F.gr_mul (h a).2 (h b).2, ← F.e_mul_gr (a := ρ b)]
    rw [← mul_assoc (F.e 1), F.e_mul_gr (a := ρ a), ← mul_assoc _ (F.e 1), mul_assoc _ (F.e 1) (F.e 1), F.e_idem]
  · change _ = _ * ‖A.sum A _‖
    rw [A.rank_sum A (left a) (by rw [mul_assoc, idem]), eq, ((ap.mul (ap' a)).mul ap).rank_mul, block (h a).2]
    rw [ap.rank_mul, size] at one; linear_combination -exc (img (ρ a) Y) X * one
  · have d : Disjoint (even '' (T ∪ V)ᶜ) (.range odd ∪ even '' (T ∪ V)) := by simp +contextual [Set.disjoint_left]; grind [TestsBoundedBy.odd_ne_even, even.injective]
    change A.sum A _ = _
    rw [← (l.apart lies d).commute.eq, mul_assoc, idem, ← A.mul_sum A (l.apart (lies_prod.1 o).1 d), full, mul_one]
  have fix : ∀ s ∈ .range odd ∪ even '' (T ∪ V), spare g s = s := by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp, by simp [f s m]]
  change A.sum A _ = _ • A.sum A _
  simp only [Near.Cells.Copies.sum_apply, smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [smul_mul', smul_mul', smul_mul', smul_mul' _ _ (ρ a), lies.fixed fix, ((lies_prod.1 o).1.apply l).fixed fix, ((lies_prod.1 o).2.apply l).fixed fix, e]

theorem exists_hiding (c : U.Countable) : ∃ J K : Site ↪ Site, (∀ s, J s ∉ U) ∧ (∀ s, K (even (J s)) = even s) ∧ ∀ g t, spare g (K t) = K (spare (g.viaEmbedding J) t) := by
  obtain ⟨g, -, sub⟩ := Near.Diagonal.exists_into (S := .range odd) Set.countable_empty c (by simp) (by simpa using Set.infinite_range_of_injective odd.injective)
  obtain ⟨J, off⟩ : ∃ J : Site ↪ Site, ∀ s, J s ∉ U := ⟨even.trans g.symm.toEmbedding, fun s m => by simpa using sub ⟨_, m, rfl⟩⟩
  obtain ⟨K, a, b⟩ : ∃ K : Site → Site, (∀ s, K (even (J s)) = even s) ∧ ∀ t, (¬∃ s, even (J s) = t) → K t = odd t :=
    ⟨_, (J.trans even).injective.extend_apply even odd, Function.extend_apply' _ _⟩
  refine ⟨J, ⟨K, fun s t => ?_⟩, off, a, fun g t => ?_⟩
  · obtain ⟨s, rfl⟩ | x := em (∃ u, even (J u) = s) <;> obtain ⟨t, rfl⟩ | y := em (∃ u, even (J u) = t)
    exacts [by simp [a], by simp [a, b _ y], by simp [a, b _ x], by simp [b _ x, b _ y]]
  change spare g (K t) = K _
  obtain ⟨t, rfl⟩ | y := em (∃ u, even (J u) = t)
  · simp [a, Equiv.Perm.viaEmbedding_apply]
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
  exacts [by simp [b _ y, g.viaEmbedding_apply_of_notMem J t (by simpa using y)], by simp [b _ y]]

variable [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {B : Banded k Z G} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {I : Type} [Countable I] {𝒰 : Ultrafilter I}
local notation "𝔅" => B.ground count apart

def Rescales (X Y : L.Sub Unit) (f : Op L →+ Op L) : Prop := ∀ x, Keeps x X → Keeps x Y → exc (img x Y) X = exc Y X * ‖f x‖ ∧ ∀ y, Keeps y X → Keeps y Y → f (x * y) = f x * f y

def stabilizingSubring (X : L.Sub Unit) : Subring (Op L) where
  carrier := {a | Keeps a X}
  zero_mem' := by simp [Keeps]
  one_mem' := by simp [Keeps]
  add_mem' a b := img_add_le.trans (sup_le a b)
  mul_mem' a b := img_mul.trans_le ((img_mono b).trans a)
  neg_mem' a := keeps_iff.2 fun v m => neg_mem (keeps_iff.1 a v m)

theorem exists_piece {c : Ground.Cell 𝔅 𝒰} {X Y : c.Sub} (t : T.Countable) (x : c.IsSub T X) (y : c.IsSub T Y) {m} (le : X m ≤ Y m) (pos : 0 < exc (Y m) (X m)) :
    ∃ ρ : Ground.seqs 𝔅 I →+* Op (c.Λ m).L, (∀ (g : Laurent.Sym) {a b}, b.1 = g • a.1 → ρ b = spare g • ρ a) ∧ (∀ {a}, (∀ i, a.1 i ∈ Ground.consts 𝔅) → Lies (.range even) (ρ a)) ∧
      (∀ {n N}, ⌈(exc (Y m) (X m))⁻¹⌉₊ ≤ N → Ground.IsCovered 𝔅 𝒰 n m (c.ρ m) → Ground.IsCovered 𝔅 𝒰 (N * n) m ρ) ∧
      ∃ f : _ →+ _, (∀ a, Lies Tᶜ a.1 → f (c.ρ m a) = ρ a) ∧ Rescales (X m) (Y m) f := by
  classical
  obtain ⟨U, u, sub, h⟩ := exists_rescaled (x.lies m) (y.lies m) t le pos
  obtain ⟨J, K, off, back, turn⟩ := exists_hiding u
  have copy {S} (s : S ⊆ T) {a : I → Op Ω} (l : Lies Sᶜ a) : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ shift J ∘ a = g • a := by
    obtain ⟨V, v, c, l⟩ := l.exists_countable
    obtain ⟨g, e⟩ := exists_extension (f := fun t => if t ∈ S then t else J t) ((t.mono s).union c) fun _ _ _ _ => by have := J.injective; grind
    exact ⟨g, by grind, funext fun i => shift_eq (l.apply i) (by grind)⟩
  let φ : Ground.seqs 𝔅 I →+* Ground.seqs 𝔅 I := ((shift J).compLeft I).restrict _ _ fun a m =>
    let ⟨g, _, e⟩ := copy (Set.empty_subset _) (a := a) (by simpa using Nominal.lies a); Set.mem_of_eq_of_mem e (Ground.copy (B := 𝔅) g ⟨a, m⟩).2
  have moved (a) : Lies (.range J) (φ a).1 := lies_pi.2 fun i => Set.image_univ ▸ lies_shift (Nominal.lies (a.1 i))
  have lies (a) : Lies (.range odd ∪ even '' .range J) (c.ρ m (φ a)) := let ⟨_, sub, v, l⟩ := (moved a).exists_countable
    (Op.lies_iff.2 ((on_even_iff v).2 fun g f => by rw [← Op.graph_smul, ← c.smul m g (l.fixed f).symm])).mono (by gcongr)
  have fresh (a) : Lies Tᶜ (φ a).1 := (moved a).mono (Set.range_subset_iff.2 fun s m => off s (sub m))
  let A := lying _ (even '' (U \ T))ᶜ ⊓ (stabilizingSubring (X m) ⊓ stabilizingSubring (Y m))
  obtain ⟨Φ, rank, const, ⟨p, q, hid, eq⟩, smul⟩ := h A.subtype (·.2)
  let ψ := ((c.ρ m).comp φ).codRestrict A fun a => ⟨(lies a).mono (by rintro _ (⟨s, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩) <;> simp [off]), x.keeps' (fresh a) m, y.keeps' (fresh a) m⟩
  obtain ⟨ρ, const, sum, smul⟩ : ∃ ρ : Ground.seqs 𝔅 I →+* Op (c.Λ m).L, (∀ a, Lies (even '' Uᶜ) (c.ρ m (φ a)) → ρ a = c.ρ m (φ a)) ∧ (∀ a, ρ a = ∑ l, p l * c.ρ m (φ a) * q l) ∧
      ∀ (g : Laurent.Sym) a b, (∀ s ∈ U, g s = s) → c.ρ m (φ b) = spare g • c.ρ m (φ a) → ρ b = spare g • ρ a :=
    ⟨Φ.comp ψ, (const <| ψ ·), (eq <| ψ ·), fun g a b => smul g (ψ a) (ψ b)⟩
  refine ⟨(shift K).comp ρ, fun g a b e => ?_, fun {a} h => ?_, fun le cov => ?_, ?_⟩
  · refine (congrArg _ (smul _ a b (fun s m => g.viaEmbedding_apply_of_notMem J s fun ⟨t, e⟩ => off t (e ▸ m)) (c.smul m _ (funext fun i => ?_)))).trans (smul_shift (turn g)).symm
    exact (congrArg (shift J) (congrFun e i)).trans (smul_shift (g.viaEmbedding_apply J)).symm
  · have l : Lies (even '' .range J) (c.ρ m (φ a)) := ((c.const m (a := φ a) fun i => let ⟨⟨g, _, e⟩, z, k⟩ := And.intro (copy (Set.empty_subset _) (a := a.1) (by simpa using Nominal.lies a.1)) (h i)
      ⟨g • z, (((Grand.Variety.emb W.C (Op Ω)).map_smul' g z).trans (congrArg (g • ·) k)).trans (congrFun e i).symm⟩).inter (lies a)).mono (by rintro _ ⟨⟨s, rfl⟩, h⟩; simpa using h)
    rw [RingHom.comp_apply, const a (l.mono (Set.image_mono (Set.range_subset_iff.2 off)))]
    exact (lies_shift l).mono (by rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩; simp [back])
  · obtain ⟨J', ev, od⟩ := exists_double J
    have same a : c.ρ m (φ a) = shift J' (c.ρ m a) := by
      obtain ⟨V, -, v, l⟩ := (Nominal.lies a.1).exists_countable
      obtain ⟨g, e⟩ := exists_extension v J.injective.injOn
      exact (c.smul m g (funext fun i => shift_eq (l.apply i) e)).trans (shift_eq (Op.lies_iff.2 ((on_even_iff v).2 fun g f => by
        rw [← Op.graph_smul, ← c.smul m g (l.fixed f).symm])) (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp [od], by simp [ev, e s m]])).symm
    have fix (g : Laurent.Sym) {z : Op (c.Λ m).L} (l : Lies (.range odd ∪ even '' U) z) : spare g • shift K z = shift K z := (smul_shift (turn g)).trans <| congrArg _ <| l.fixed <| by
      rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp, by simp [g.viaEmbedding_apply_of_notMem J s fun ⟨t, e⟩ => off t (e ▸ m)]]
    refine (cov.map (T := (shift K).comp (shift J')) ⟨fun g z => ((smul_shift (turn g)).trans (congrArg _ (smul_shift fun t => ?_))).symm, fun l =>
      (lies_shift (lies_shift l)).mono (by rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩; simp [ev, back])⟩).compress le (fun g l => (hid l).imp (fix g) (fix g)) fun a => ?_
    · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [ev, od, Equiv.Perm.viaEmbedding_apply]
    simp only [RingHom.comp_apply, sum, map_sum, map_mul, same]
  obtain ⟨J', ev, od⟩ : ∃ J' : Site ↪ Site, (∀ s, J' (even s) = even (if s ∈ T then s else J s)) ∧ ∀ s, J' (odd s) = odd s :=
    exists_double ⟨fun s => if s ∈ T then s else J s, fun _ _ => by have := J.injective; clear * - this off sub; grind⟩
  have fix {P : (c.Λ m).L.Sub Unit} (o : On (.range odd ∪ even '' T) P) : TestsBoundedBy.move J' P = P :=
    (TestsBoundedBy.move_eq (g := 1) o (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp [od], by simp [ev, m]])).trans (by simp)
  have image (z) {P : (c.Λ m).L.Sub Unit} (o : On (.range odd ∪ even '' T) P) : img (shift J' z) P = TestsBoundedBy.move J' (img z P) := by nth_rw 1 [← fix o]; exact img_map _
  have mem {z} (a : Keeps z (X m)) (b : Keeps z (Y m)) : shift J' z ∈ A := by
    refine ⟨(lies_shift (Nominal.lies z)).mono ?_, (image z (x.lies m)).trans_le (((TestsBoundedBy.move J').le_iff.2 a).trans (fix (x.lies m)).le),
      (image z (y.lies m)).trans_le (((TestsBoundedBy.move J').le_iff.2 b).trans (fix (y.lies m)).le)⟩
    rintro _ ⟨s, -, rfl⟩
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s
    exacts [by by_cases m : s ∈ T <;> simp [ev, m, off], by simp [od]]
  let f : Op (c.Λ m).L →+ _ := .mk' (fun z => shift K (∑ l, p l * shift J' z * q l)) fun _ _ => by simp only [map_add, mul_add, add_mul, sum_add_distrib]
  have val {z} (h) : f z = shift K (Φ ⟨shift J' z, h⟩) := congrArg (shift K) (eq ⟨_, h⟩).symm
  refine ⟨f, fun a l => congrArg (shift K) ?_, fun z a b => ⟨?_, fun w s t => ?_⟩⟩
  · obtain ⟨V, out, v, l⟩ := l.exists_countable
    obtain ⟨g, e⟩ := exists_extension v J.injective.injOn
    rw [sum, c.smul m g (a := a) (b := φ a) (funext fun i => shift_eq (l.apply i) e), shift_eq (g := spare g) (Op.lies_iff.2 ((on_even_iff v).2 fun g f => by
      rw [← Op.graph_smul, ← c.smul m g (l.fixed f).symm])) (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩); exacts [by simp [od], by simp [ev, e s m, show s ∉ T from out m]])]
  · rw [val (mem a b), norm_shift, ← rank, Subring.subtype_apply, image z (y.lies m), ← (TestsBoundedBy.move J').excess_hom_eq, fix (x.lies m)]
  rw [val (mem a b), val (mem s t), ← map_mul, ← map_mul, val ((map_mul (shift J') z w).symm ▸ mul_mem (mem a b) (mem s t))]
  exact congrArg _ (congrArg Φ (Subtype.ext (map_mul (shift J') z w)))

theorem hasPieces : Ground.HasPieces 𝔅 𝒰 := fun c T X Y t x y le pos => by
  obtain ⟨θ, z, small⟩ := exists_between (sub_pos.2 pos)
  have one : θ ≤ 1 := by linarith [rk_le_one (Ground.Cell.limit Y), rk_nonneg (Ground.Cell.limit X)]
  obtain ⟨n, cov⟩ := c.covered
  have this (m) : ∃ ρ : Ground.seqs 𝔅 I →+* Op (c.Λ m).L, Ground.IsCovered 𝔅 𝒰 (⌈θ⁻¹⌉₊ * n) m ρ ∧
      (∀ (g : Laurent.Sym) {a b}, b.1 = g • a.1 → ρ b = spare g • ρ a) ∧ (∀ {a}, (∀ i, a.1 i ∈ Ground.consts 𝔅) → Lies (.range even) (ρ a)) ∧
      (∀ a, θ * ‖ρ a‖ ≤ ‖c.ρ m a‖ ∧ θ * (1 - ‖ρ a‖) ≤ 1 - ‖c.ρ m a‖) ∧ (θ ≤ exc (Y m) (X m) → ∃ f : _ →+ _, (∀ a, Lies Tᶜ a.1 → f (c.ρ m a) = ρ a) ∧ Rescales (X m) (Y m) f) := by
    by_cases big : θ ≤ exc (Y m) (X m); swap
    · exact ⟨c.ρ m, (cov m).compress (n := 1) (p := 1) (q := 1) (by simpa) (by simp) (by simp), c.smul m, c.const m, fun _ => ⟨mul_le_of_le_one_left (norm_nonneg _) one, mul_le_of_le_one_left (sub_nonneg.2 (Laurent.rank_le_one _)) one⟩, (absurd · big)⟩
    obtain ⟨ρ, smul, const, new, rank⟩ := exists_piece t x y (le m) (z.trans_le big)
    refine ⟨ρ, new (by gcongr) (cov m), smul, const, fun a => ?_, fun _ => rank⟩
    obtain ⟨g, -, l⟩ := Near.Diagonal.exists_move Set.countable_empty t (by simp) (Nominal.lies a.1)
    rw [← rank_smul (spare g) (ρ a), ← rank_smul (spare g) (c.ρ m a), ← smul g (b := Ground.copy g a) rfl, ← c.smul m g (b := Ground.copy g a) rfl]
    obtain ⟨f, e, h⟩ := rank
    have rank := (h _ (x.keeps' (a := Ground.copy g a) l m) (y.keeps' l m)).1
    rw [e _ l] at rank
    generalize Ground.copy g a = a at rank
    have := sub_nonneg.2 (Laurent.rank_le_one (ρ a))
    grw [big, mul_one_sub, ← rank, excess_of_ge₂ (le m)]
    exact ⟨(excess_le_rk₂ ..).trans (rk_mono img_le_range), by
      linarith [rk_le_rk_add_excess (img (c.ρ m a) (Y m)) (X m), Stable.rk_img (c.ρ m a) (Y m), rk_mono (inf_le_right (a := Y m) (b := (c.ρ m a).ker)), Op.rk_ker (x := c.ρ m a)]⟩
  choose ρ new smul const below rank using this
  obtain ⟨r, h⟩ := c.below
  refine ⟨⟨c.Λ, ρ, smul, const, ⟨θ⁻¹ * r, fun m a => ?_⟩, _, new⟩, t, x, y, le, ?_⟩
  · simp only [mul_assoc, le_inv_mul_iff₀ z]; exact ⟨(below m a).1.trans (h m a).1, (below m a).2.trans (h m a).2⟩
  exact (((Maass.tendsto_rk_ultralimit _ Y).sub (Maass.tendsto_rk_ultralimit _ X)).eventually_const_le small).mono fun m l => rank m (l.trans (excess_of_ge₂ (le m)).ge)

end FormsAsCovers.Summit.Prime.Banded
