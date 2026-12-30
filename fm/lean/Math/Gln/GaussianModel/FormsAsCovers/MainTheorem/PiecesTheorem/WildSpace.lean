import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestsOfLimits
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.FormulaIndependence
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.RankMultiplicativity

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SitedFieldEmbedding)

local notation "late" => hyperfilter ℕ

variable {B : Ground} {I J ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {S T U : Set Site}

theorem excess_preimage_le {N : Lin} [Ranked N] (a : Op N) (X Y) : exc (pre a X) (pre a Y) ≤ exc X Y := by rw [← Stable.exc_img_eq_exc_pre]; exact excess_mono₃ (img_le_iff.2 le_rfl) le_rfl

theorem dist_graph_le {L : Lin} [Tensor L] [Complete L] [Products L] {p q x : Op L} {R : L.Sub (Unit ⊕ Unit)} {δ : ℝ} (mem : ∀ w, w ∈ R ↔ p (w (.inl ())) = q (w (.inr ())))
    (big : 1 - δ / 3 ≤ ‖q‖) (near : ‖q * x - p‖ ≤ δ / 3) : dist x.graph R ≤ δ := by
  let K := (q * x - p).ker.comap (.fst : Mat (Unit ⊕ Unit) Unit)
  have cut Y : exc Y (Y ⊓ K) ≤ δ / 3 := by
    grw [excess_inf_le₂, excess_self₃, zero_add, show Y ≤ (⊤ : L.Sub Unit).comap .fst by simp, excess_comap_le₄]; simpa [excess_eq_rank_sub_rank_inf₂] using near
  have ker w : w ∈ K ↔ q (x (w (.inl ()))) = p (w (.inl ())) := by simp [K, sub_eq_zero]
  have lo : x.graph ⊓ K ≤ R := fun w m => (mem w).2 (by rw [← (ker w).1 m.2, mem_graph.1 m.1])
  have hi : R ⊓ K ≤ q.ker.map .inr ⊔ x.graph := fun w m => mem_sup.2 ⟨_, ⟨fun _ => w (.inr ()) - x (w (.inl ())), Op.mem_ker.2 (by simp [(ker w).1 m.2, (mem w).1 m.1]), rfl⟩,
    Sum.elim (fun _ => w (.inl ())) fun _ => x (w (.inl ())), mem_graph.2 rfl, by ext (_ | _) <;> simp⟩
  grw [dist_eq_excess_add_excess, excess_triangle₄ _ (x.graph ⊓ K) R, excess_triangle₄ R (R ⊓ K), cut, cut, excess_eq_zero₂.2 lo, hi, excess_sup_le₂, excess_self₃, excess_le_rk₂, rk_map_le, Op.rk_ker]
  linarith

theorem Ground.Tame.ratio_off [Countable J] (A : B.Tame 𝒮) (k : T.Countable) {x : Op A.L} (l : Lies Tᶜ x) {ε : ℝ} (pos : 0 < ε) : ∃ (y : Fin 3 → Op A.L) (a : Fin 3 → B.seqs J),
    (∀ i, A.ι (y i) = UltraPower.mk 𝒮 (a i).1) ∧ (∀ i, Lies Tᶜ (a i).1) ∧ 1 - ε ≤ ‖y 2‖ ∧ ‖x * y 2 - y 0‖ ≤ ε ∧ ‖y 2 * x - y 1‖ ≤ ε := by
  obtain ⟨S, sub, cS, l⟩ := l.exists_countable
  obtain ⟨p, p', q, h⟩ := A.hasRatios x ε pos
  obtain ⟨U, -, cU, o⟩ := (Nominal.lies fun i => (![p, p', q] i).1.2.1).exists_countable
  obtain ⟨g, f, d⟩ := exists_away cS k cU (Set.subset_compl_iff_disjoint_right.1 sub)
  refine ⟨fun i => g • (![p, p', q] i).1.1, fun i => copy g (![p, p', q] i).1.2, fun i => ?_, fun i => ((lies_pi.1 o i).image g).mono d.subset_compl_left, ?_⟩
  · exact (map_smul ..).trans ((congrArg (g • ·) (![p, p', q] i).2).trans (UltraPower.smul_mk ..))
  rw [← l.fixed f]; simpa [← smul_mul', ← smul_sub] using h

namespace Ground.Cell
variable (c : B.Cell 𝒰)

@[reducible] def based (T : Set Site) : Class c.L where
  Mem X := ∃ Y, c.IsSub T Y ∧ limit Y = X
  top := ⟨_, .top, ultralimit_top₂ ..⟩
  inf := fun ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, a.inf b, p ▸ q ▸ ultralimit_inf ..⟩
  map := fun ⟨_, a, p⟩ => ⟨_, isSub_iff.2 fun m => Class.map _ (isSub_iff.1 a m), by subst p; exact ultralimit_map₂ ..⟩
  comap := fun ⟨_, a, p⟩ => ⟨_, isSub_iff.2 fun m => Class.comap _ (isSub_iff.1 a m), by subst p; exact ultralimit_comap ..⟩

variable {c}

theorem based_mono {X : c.L.Sub ι} (l : T ⊆ U) : c.based T X → c.based U X := fun ⟨Y, a, e⟩ => ⟨Y, a.mono l, e⟩

theorem based_of_near {X : c.L.Sub ι} (h : ∀ ε > 0, ∃ T Y, T.Countable ∧ c.based T Y ∧ dist X Y ≤ ε) : ∃ T, T.Countable ∧ c.based T X := by
  choose T Y k b near using fun n : ℕ => h _ n.one_div_pos_of_nat
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  choose Z z best using fun m : ℕ => (Metric.infDist_lt_iff (x := X m) (s := {Z | c.subs (⋃ n, T n) m Z}) ⟨⊤, (c.subs _ m).top⟩).1 (lt_add_of_pos_right _ m.one_div_pos_of_nat)
  refine ⟨_, Set.countable_iUnion k, Z, isSub_iff.2 z, (dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_one_ultrafilter fun n => le_trans ?_ (near n))).symm⟩
  obtain ⟨W, w, e⟩ := based_mono (Set.subset_iUnion T n) (b n)
  simpa [← e] using le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit late X Z) ((tendsto_dist_ultralimit late X W).add tendsto_one_div_add_one_ultrafilter) fun m =>
    (best m).le.trans (add_le_add (Metric.infDist_le_dist_of_mem (isSub_iff.1 w m)) le_rfl)

variable [Countable I] [Countable J] {A : B.Tame 𝒮}

theorem based_graph (k : T.Countable) {a : B.seqs I} (l : Lies T a.1) : c.based T (c.op a).graph :=
  ⟨_, ⟨fun m => (on_even_iff k).2 fun g f => by rw [← Op.graph_smul]; exact congrArg _ (c.smul m g (l.fixed f).symm).symm, fun m b o v e => by
    have k : a * b = b * a := Subtype.ext (funext fun i => Apart.commute ⟨T, lies_pi.1 l i, lies_pi.1 o i⟩)
    replace k := congrArg (c.ρ m · (v (.inl ()))) k
    rw [mem_graph] at e ⊢; simp_all⟩, (graph_ultralimitOperator (c.ρ · a)).symm⟩

theorem based_emb {π : I → J} (h : 𝒰.map π = 𝒮) (X : A.L.Sub ι) : ∃ T, T.Countable ∧ c.based T ((c.along π h).emb A X) := by
  have key (x : Op A.L) : ∃ T, T.Countable ∧ c.based T ((c.along π h).emb A x.graph) := based_of_near fun δ d => by
    obtain ⟨_, ⟨⟨p, a⟩, pa⟩, ⟨⟨q, b⟩, qb⟩, big, -, (near : ‖q * x - p‖ ≤ _)⟩ := A.hasRatios x (δ / 3) (by positivity)
    obtain ⟨T, -, k, l⟩ := (Nominal.lies fun s => (B.pull π (cond s a (-b))).1).exists_countable
    have u := c.based_graph k (lies_pi.1 l true); have v := c.based_graph k (lies_pi.1 l false)
    let R := Op.null fun _ : Unit => Sum.elim (fun _ : Unit => p) fun _ : Unit => -q
    have mem w : w ∈ R ↔ p (w (.inl ())) = q (w (.inr ())) := by simp [R, add_neg_eq_zero]
    refine ⟨T, (c.along π h).emb A R, k, ?_, ?_⟩
    · rw [Stab.map_null]
      have e {y} {s : B.seqs J} (e : A.ι y = UltraPower.mk 𝒮 s.1) : y.map ((c.along π h).emb A).toHom = c.op (B.pull π s) := by rw [map_emb, act_eq _ e]; rfl
      refine Op.null_mem (P := c.based T) ?_
      rintro _ (_ | _)
      · rw [Sum.elim_inl, e (y := p) (s := a) pa]; exact u
      rw [Sum.elim_inr, e (s := -b) (by simpa using show A.ι q = UltraPower.mk 𝒮 b.1 from qb)]; exact v
    clear_value R; clear u v l pa
    exact (((c.along π h).emb A).dist_eq (X := x.graph) (Y := R)).trans_le (dist_graph_le mem big near)
  have := Fintype.ofFinite ι
  obtain ⟨M, rfl⟩ := Op.exists_null X
  simp only [← Op.graph_map] at key
  choose T k b using fun i : ι × ι => key (M i.1 i.2)
  refine ⟨_, Set.countable_iUnion k, ?_⟩
  rw [Stab.map_null]
  exact Op.null_mem (P := c.based _) fun i j => based_mono (Set.subset_iUnion T (i, j)) (b (i, j))

theorem emb_perm (c : B.Cell 𝒮) (g) (X : A.L.Sub ι) : c.emb A (perm g X) = perm (spare g) (c.emb A X) := by
  have := Fintype.ofFinite ι
  obtain ⟨M, rfl⟩ := Op.exists_null X
  simp only [FormsAsCovers.Tuples.Stab.map_null, map_emb]; congr 1 with i j : 2; exact c.act_smul A g _

theorem keeps_act {c : B.Cell 𝒮} {X} (k : T.Countable) (b : c.based T X) {x} (l : Lies Tᶜ x) : Keeps (c.act A x) X := by
  obtain ⟨Y, y, e⟩ := b
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun δ d => ?_) (exc_nonneg ..))
  obtain ⟨z, a, rep, o, big, -, near⟩ := A.ratio_off k l (half_pos d)
  have keeps i : X ≤ pre (c.act A (z i)) X := by rw [c.act_eq (rep i), ← e]; exact img_le_iff.1 (keeps_ultralimitOperator (y.keeps' (o i)))
  have le : X ⊓ (c.act A (z 2 * x - z 1)).ker ≤ pre (c.act A x) (pre (c.act A (z 2)) X) := fun v ⟨m, n⟩ => by
    simpa [show c.act A (z 2) (c.act A x (v ())) = c.act A (z 1) (v ()) by simpa [sub_eq_zero] using Op.mem_ker.1 n] using keeps 1 m
  have r := Stable.exc_img_eq_exc_pre (c.act A (z 2)) ⊤ X
  grw [Stable.exc_img_eq_exc_pre, excess_triangle₄ _ (X ⊓ (c.act A (z 2 * x - z 1)).ker), excess_inf_le₂, le, excess_self₃, excess_mono₃ (le_top (a := X)) le_rfl, excess_preimage_le, excess_of_ge₂ (keeps 2)]
  simp [excess_eq_rank_sub_rank_inf₂, -map_sub] at r ⊢
  linarith [rk_mono (inf_le_right (a := (c.act A (z 2)).range) (b := X))]

theorem IsPiece.excess_img_act_limit {c c' : B.Cell 𝒮} {Z Z'} (p : c.IsPiece T Z Z' c') {x} (l : Lies Tᶜ x) :
    exc (img (c.act A x) (limit Z')) (limit Z) = exc (limit Z') (limit Z) * ‖x‖ := eq_of_forall_dist_le fun δ d => by
  obtain ⟨z, a, rep, o, big, near, -⟩ := A.ratio_off p.1 l (show 0 < δ / 4 by positivity)
  let r y := exc (img (c.act A y) (limit Z')) (limit Z)
  have int i : r (z i) = exc (limit Z') (limit Z) * ‖z i‖ := by
    simp only [r]; rw [← rank_hom (c'.act A), c.act_eq (rep i), c'.act_eq (rep i), op_apply, img_ultralimitOperator]
    exact tendsto_nhds_unique ((tendsto_exc_ultralimit late _ Z).congr' (p.rank.mono fun _ e => e _ (o i))) ((tendsto_exc_ultralimit late Z' Z).mul (tendsto_norm_ultralimitOperator _))
  have lip u v : r u ≤ r v + ‖u - v‖ := by
    have : pre (c.act A v) (limit Z) ⊓ (c.act A (u - v)).ker ≤ pre (c.act A u) (limit Z) := fun w ⟨m, n⟩ => by
      simpa [show c.act A u (w ()) = c.act A v (w ()) by simpa [sub_eq_zero] using Op.mem_ker.1 n] using m
    simp only [r, Stable.exc_img_eq_exc_pre]; grw [← this, excess_inf_le₂, excess_mono₃ (le_top (a := limit Z')) (le_refl (Op.ker _))]; simp [excess_eq_rank_sub_rank_inf₂ ⊤, -map_sub]
  have lo : r (x * z 2) ≤ r x := excess_mono₃ (by rw [map_mul, img_mul]; exact img_mono (keeps_act p.1 ⟨_, p.3, rfl⟩ (A.ι.lies_iff.1 (rep 2 ▸ UltraPower.lies_mk 𝒮 (lies_pi.1 (o 2)))))) le_rfl
  have hi : r x ≤ r (x * z 2) + δ / 4 := by
    have k : img (c.act A (z 2)) (limit Z') ≤ limit Z' := c.act_eq (rep 2) ▸ keeps_ultralimitOperator (p.3.keeps' (o 2))
    have := (Stable.exc_img_img_le (c.act A (z 2)) ⊤ (limit Z'))
    rw [excess_of_ge₂ (img_mono le_top), excess_of_ge₂ le_top] at this
    simp only [r, map_mul, img_mul]; grw [excess_triangle₄ _ (img (c.act A x) (img (c.act A (z 2)) (limit Z'))), Stable.exc_img_img_le, excess_of_ge₂ k]
    simp at this; linarith
  have one : exc (limit Z') (limit Z) ≤ 1 := by grw [excess_le_rk₂, le_top (a := limit Z')]; simp
  have := abs_le.1 ((abs_norm_sub_norm_le ..).trans near)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith [lip (x * z 2) (z 0), lip (z 0) (x * z 2), norm_sub_rev (z 0) (x * z 2), int 0, rank_sylvester x (z 2), rank_mul_le_left x (z 2), exc_nonneg (limit Z') (limit Z)]

theorem exists_wild {k : Lin} [Tensor k] [Complete k] [Products k] (j : SitedFieldEmbedding k A.L) (const : ∀ u ∈ B.consts, ∃ x, A.ι (up j x) = UltraPower.mk 𝒮 fun _ => u)
    {π : I → J} (h : 𝒰.map π = 𝒮) {P : c.Sub} (cS : S.Countable) (sub : c.IsSub S P) (copies : c.HasCopies P) :
    ∃ (N : Lin) (_ : Sited N) (i : SitedFieldEmbedding k N) (e : Emb N c.L) (Q : N.Sub Unit), e Q = limit P ∧ Acts i ∧ i.range.Swaps ⊤ ∧
      ∀ {ι : Type} [Finite ι], (∀ X : k.Sub ι, e (i X) = (c.along π h).emb A (j X)) ∧ (∀ g (X : N.Sub ι), e (perm g X) = perm (spare g) (e X)) ∧
        ∀ X : N.Sub ι, ∃ T, T.Countable ∧ c.based T (e X) := by
  let φ : Emb k c.L := ((c.along π h).emb A).comp j.toEmb
  have val (x : Op k) : x.map φ.toHom = (c.along π h).act A (up j x) := (Op.graph_inj.1 ((Op.graph_map ..).trans ((Op.graph_map ..).trans (congrArg ((c.along π h).emb A ·) (Op.graph_map j.toHom x))).symm)).trans ((c.along π h).map_emb A (up j x))
  have eqv {ι : Type} [Finite ι] g (X : k.Sub ι) : φ (perm g X) = perm (spare g) (φ X) := (congrArg _ (j.map_perm g X)).trans ((c.along π h).emb_perm g _)
  let F g := perm (spare g) (limit P)
  have cop : Labels.Copies φ S F := by
    refine ⟨cS, fun e => On.congr (on_ultralimit (.of_forall sub.lies)) (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩) <;> simp [*]), fun g a l => ?_, fun {g R} t cR f => ?_⟩
    · rw [val, map_smul, act_smul]
      exact (img_smul ..).trans_le <| (perm _).mono <| keeps_act (c := c.along π h) cS
        ⟨P, ⟨sub.lies, fun m a o => sub.keeps m (a := B.pull π a) (lies_pi.2 fun _ => lies_pi.1 o _)⟩, rfl⟩ ((up j).lies_iff.2 l)
    choose a rep using fun p : t => UltraPower.mk_surjective 𝒮 (A.ι (up j p.1.1))
    obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range a.uncurry)
    obtain ⟨b, each⟩ := Set.countable_iff_exists_subset_range.1 (t.countable_toSet.image Prod.snd)
    obtain ⟨θ, l, ⟨u, m, e, conj⟩, moves⟩ := copies g R x b cR f
    obtain ⟨y, q⟩ := const u m
    obtain ⟨i⟩ := 𝒰.neBot.nonempty
    have unit : IsUnit u := congrFun e i ▸ θ.isUnit.map ((Pi.evalRingHom _ i).comp (Subring.subtype _))
    refine ⟨(isUnit_iff_rank.2 (show ‖y‖ = 1 by simpa [← q] using isUnit_iff_rank.1 ((Pi.isUnit_iff.2 fun _ => unit).map (UltraPower.mk 𝒮)))).unit,
      (up j).lies_iff.1 (A.ι.lies_iff.1 (q ▸ UltraPower.lies_mk 𝒮 fun _ => congrFun e i ▸ lies_pi.1 l i)), fun p m => ⟨(up j).injective (A.ι.injective ?_), ?_⟩⟩
    · simp only [IsUnit.unit_spec, map_mul, map_smul, q, ← rep ⟨p, m⟩, UltraPower.smul_mk]
      simp only [← map_mul]; congr 1 with s
      obtain ⟨n, e⟩ := all ⟨(⟨p, m⟩, s), rfl⟩; simpa [e] using conj n
    obtain ⟨n, k⟩ := each ⟨p, m, rfl⟩
    rw [IsUnit.unit_spec, (val y).trans <| (act_eq (a := ⟨_, B.mem_seqs.2 fun _ => B.le ‹u ∈ _›⟩) _ q).trans (congrArg c.op (Subtype.ext e.symm) : _ = c.op θ)]
    simp only [F, ← ultralimit_perm, op_apply, img_ultralimitOperator, ← k, moves]
  let C : Class c.L := ⟨fun X => Labels.Copies.FormulaCopies φ F (fun g => perm (spare g) X) ∧ ∃ T, T.Countable ∧ c.based T X, ⟨by simpa using .top, ∅, by simp, Class.top _⟩,
    fun ⟨a, T, k, x⟩ ⟨b, U, l, y⟩ => ⟨by simpa using a.inf b, _, k.union l, Class.inf _ (based_mono (by simp) x) (based_mono (by simp) y)⟩,
    fun ⟨a, T, k, x⟩ => ⟨by simpa using a.map _, T, k, Class.map _ x⟩, fun ⟨a, T, k, x⟩ => ⟨by simpa using a.comap _, T, k, Class.comap _ x⟩⟩
  have moved {ι : Type} [Finite ι] g {X : c.L.Sub ι} : C X → C (perm (spare g) X) := fun ⟨a, T, k, Y, y, e⟩ =>
    ⟨by simpa [perm_mul] using a.copy g, _, k.image g, _, y.copy g, e ▸ ultralimit_perm ..⟩
  let restrict {L : Lin} [Ranked L] (ψ : Emb L c.L) (m : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C (ψ X)) : Emb L C.lin :=
    ⟨.mk' (fun X => C.toLin _ (m X)) (fun X Y => C.incl_eq_iff.1 (ψ.map_inf X Y)) (fun f X => C.incl_eq_iff.1 (ψ.map_map f X))
      fun f X => C.incl_eq_iff.1 (ψ.map_comap f X), fun X => (C.rk_incl _).symm.trans (ψ.rk_eq X)⟩
  let s : Sited C.lin := {
    perm g := restrict ((perm (spare g)).comp C.emb) fun X => moved g (C.incl_mem X)
    perm_one X := C.incl_eq_iff.1 (show perm (spare 1) (C.incl X) = _ by simp)
    perm_mul g b X := C.incl_eq_iff.1 (show perm (spare (g * b)) (C.incl X) = perm (spare g) (perm (spare b) (C.incl X)) by rw [map_mul, perm_mul])
    exists_fixed X := (C.incl_mem X).1.sites.imp fun _ q => ⟨q.1, fun g f => C.incl_eq_iff.1 ((q.2.1 g 1 f).trans (by simp))⟩ }
  let i : SitedFieldEmbedding k C.lin := ⟨restrict φ fun X => ⟨by simpa only [eqv] using Labels.Copies.named_perm_subspace (j := φ) (P := F) X, based_emb h _⟩, fun g X => C.incl_eq_iff.1 (eqv g X)⟩
  have same (a : Op k) (v : C.lin.M) : a.map i.toHom v = a.map φ.toHom v :=
    (mem_graph (x := Sum.elim (fun _ => v) fun _ => a.map φ.toHom v)).1 <| by
      rw [Op.graph_map]; show _ ∈ φ a.graph; rw [← Op.graph_map]; exact (mem_graph (L := c.L)).2 rfl
  refine ⟨_, s, i, C.emb, C.toLin (limit P) ⟨cop.named, S, cS, P, sub, rfl⟩, rfl, FormsAsCovers.Labels.acts_of_keeps ?_, fun g R k f ι _ X _ ε pos => ?_, fun _ => rfl, fun _ _ => rfl, fun X => (C.incl_mem X).2⟩
  · rintro ι _ X T a ⟨U, sub, cU, fix⟩ l
    obtain ⟨W, cW, -, keeps⟩ := (C.incl_mem X).1.sites
    obtain ⟨A, out, cA, l⟩ := l.exists_countable
    obtain ⟨g, u, v⟩ := exists_away cU cA cW (Set.disjoint_left.2 fun _ m n => out n (sub m))
    have := keeps g _ ((l.image g⁻¹).mono (by rintro _ ⟨s, m, rfl⟩ n; exact Set.disjoint_left.1 v m ⟨_, n, by simp⟩))
    rw [smul_inv_smul, show perm (spare g) (C.incl X) = C.incl X from congrArg (C.incl ·) (fix g u)] at this
    simp only [same]; exact this
  obtain ⟨θ, l, e⟩ := ((cop.frequently k f).and_eventually ((C.incl_mem X).1.turns g 1)).exists
  simp only [mul_one, MonoidHom.map_one, perm_one] at e
  refine ⟨(θ.1.map i.toHom).graph, by simp, by simpa using Op.lies_iff.1 l, Op.isPacking_graph.2 (Labels.Copies.isUnit i.toEmb θ), (dist_le_zero.2 ?_).trans_lt pos⟩
  replace e := (Op.turn_eq_iff (Labels.Copies.isUnit φ θ)).1 e
  simp only [Op.turn_eq_iff (Labels.Copies.isUnit i.toEmb θ), same]; exact e

end Ground.Cell
end FormsAsCovers.Summit.Prime
