import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.RiemannRoch.Tower

noncomputable section
namespace GaussianFoundations.Points.Closed
open Lin.Sub Filter Topology Galois Integers Limit
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem exists_disjoint [HasCopies L] {X V C : L.Sub ι} (c : Neutral C) (v : V ⊓ C = ⊥) (r : rk X + rk C ≤ Nat.card ι) :
    ∃ D, Neutral D ∧ rk D = rk C ∧ V ⊓ D = ⊥ ∧ X ⊓ D = ⊥ := by
  choose D n v r x using fun n => SubField.exists_generic (k := constants L) (F := ⊤) (X := X) le_top (hasPackings le_rfl)
    (.of_hasSwaps HasCopies.swaps) (by simp) c v r (RiemannRochFamily.tolerance_pos₂ n)
  obtain ⟨L', _, ⟨Λ⟩⟩ := exists_power L
  obtain ⟨Y, t⟩ := ModelUltralimit.exists_lim ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ (X := D) (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩))
  have := Λ.emb.neBot_copies Λ.keeps (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  have key (U : L.Sub ι) {a} (h : Tendsto (fun n => rk (U ⊓ D n)) atTop (𝓝 a)) : ∀ᶠ c : Copy L' L in Λ.emb.copies, rk (U ⊓ c Y) = a := by
    filter_upwards [Λ.emb.eventually_dom Y, Λ.emb.eventually_dom (Λ.emb U), Λ.emb.eventually_fix U] with c y u e
    rw [← e, ← c.emb.map_inf u y, c.emb.rk_eq (c.dom.inf u y)]
    exact tendsto_nhds_unique ((Λ.to_emb U).inf t).tendsto_rk (h.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨c, d, h⟩ := ((Λ.emb.eventually_dom Y).and ((key ⊤ (a := rk C) (by simp [r])).and ((key V (a := 0) (by simp [v])).and
    (key X (squeeze_zero (by simp) x RiemannRochFamily.tendsto_tolerance_atTop))))).exists
  exact ⟨_, c.neutral d (Λ.strict_le ⟨D, t, n⟩), by simpa using h⟩

theorem exists_ker [HasCopies L] {B : L.Sub α} (n : Neutral B) (r : rk B + 1 = Nat.card α) : ∃ p : L.Map α Unit, Neutral p.graph ∧ p.ker = B := by
  obtain ⟨C, c, e, v, x⟩ := exists_disjoint (X := B.prod (⊤ : L.Sub Unit)) (V := .prod ⊤ ⊥) (C := .prod ⊥ ⊤) (by in_class)
    (by ext; simp [funext_iff, and_comm]) (by simp [r])
  have top : B.prod ⊤ ⊔ C = ⊤ := eq_of_le_of_rk_le le_top (by have := rk_sup_add_inf (B.prod ⊤) C; simp [x, e, r] at this; simp [this])
  have rel a y : (B.prod ⊥ ⊔ C).Rel a y ↔ ∃ b ∈ B, Sum.elim (a - b) y ∈ C := by
    refine mem_sup.trans ⟨fun ⟨u, m, w, c, e⟩ => ⟨_, (mem_prod.1 m).1, ?_⟩,
      fun ⟨b, m, c⟩ => ⟨Sum.elim b 0, by simpa [funext_iff], _, c, by ext (_ | _) <;> simp⟩⟩
    obtain rfl := eq_sub_of_add_eq' e
    convert c; ext (_ | i); exacts [rfl, by simp [show u (.inr i) = 0 from congrFun (mem_prod.1 m).2 i]]
  refine ⟨.ofGraph (B.prod ⊥ ⊔ C) (top_unique fun a _ => ?_) (bot_unique fun y h => ?_), by rw [Lin.Map.graph_ofGraph]; in_class, ?_⟩
  · obtain ⟨u, m, w, c, e⟩ := mem_sup.1 (top.ge (mem_top (x := Sum.elim a 0)))
    obtain rfl := eq_sub_of_add_eq' e
    exact mem_map_fst.2 ⟨fun i => -u (.inr i), (rel _ _).2 ⟨_, (mem_prod.1 m).1, by convert c; ext (_ | _) <;> simp⟩⟩
  · obtain ⟨b, m, c⟩ := (rel _ _).1 (show Lin.Sub.Rel _ 0 y by simpa [Lin.Sub.Rel] using h)
    exact funext fun i => congrFun (x.le ⟨mem_prod.2 ⟨sub_mem (zero_mem B) m, trivial⟩, c⟩) (.inr i)
  · ext a; rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, ← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, rel]
    refine ⟨fun ⟨b, m, c⟩ => ?_, fun m => ⟨a, m, by simp⟩⟩
    rwa [show a = b from sub_eq_zero.1 (funext fun i => congrFun (v.le (mem_inf.2 (.symm ⟨c, by simp [funext_iff]⟩))) (.inl i))]

section
variable (p : L.Map α Unit) {X : L.Sub ι} {B : L.Sub Unit}

def each (ι : Type) [Finite ι] : L.Map (ι × α) ι :=
  ⟨fun x i => p (fun a => x (i, a)) (), packAlong ι p.graph, fun x y => by simp [Lin.Sub.Rel, mem_packAlong, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]⟩

theorem each_apply (x : ι × α → L.M) (i) : each p ι x i = p (fun a => x (i, a)) () := rfl

theorem mem_each {x y} : Sum.elim x y ∈ packAlong ι p.graph ↔ each p ι x = y := by
  simp [mem_packAlong, Lin.Map.mem_graph, funext_iff, Unique.forall_iff, each_apply]

def press (X : L.Sub ι) : L.Sub ι := pack (packAlong ι p.graph) (X.left α)

theorem press_eq : press p X = (each p ι).image (X.left α) := by ext; simp only [press, mem_pack, mem_each, Lin.Map.mem_image]

theorem press_map (f : Mat ι κ) : press p (X.map f) = (press p X).map f := by
  have e x := (mem_each p).1 (packAlong_natural f ((mem_each p (x := x)).2 rfl))
  rw [press_eq, press_eq, left_map]; ext; simp [-Mat.left_app, e]

variable {p} (h : p.ker = B.pow α)
include h

theorem ker_each : (each p ι).ker = (B.pow ι).left α := by
  have e x : p x () = 0 ↔ x ∈ B.pow α := by rw [← h]; simp [funext_iff, Unique.forall_iff]
  ext; simpa [funext_iff, each_apply, e] using forall_comm

theorem rk_press : rk (press p X) = Nat.card α * exc X (B.pow ι) := by
  rw [press_eq, Lin.Map.rk_image, ker_each h, exc, ← left_sup, rk_left, rk_left, exc, mul_sub]

theorem press_sup {Y} (l : Y ≤ B.pow ι) : press p (X ⊔ Y) = press p X :=
  (eq_of_le_of_rk_le (pack_mono (by simp [left_sup])) (by rw [rk_press h, rk_press h, exc, exc, sup_assoc, sup_eq_right.2 l])).symm

omit h in
theorem press_le (i : Indep p.graph X) : press p X ≤ X := by
  rw [press_eq, Lin.Map.image_le_iff]; intro x m
  obtain ⟨y, hy, e⟩ := (SetLike.ext_iff.1 (map_tens i .fst) fun q => x q.swap).1 (by simpa using m)
  have e a j : y (.inl a, j) = x (j, a) := by simpa using congrFun e (a, j)
  have hy := mem_tens.1 hy
  rw [Lin.Map.mem_preimage]; convert hy.2 (.inr ()) using 2 with j
  simpa only [e, each_apply] using congrFun (Lin.Map.mem_graph.1 (hy.1 j)) ()

end

theorem exists_hotel {A T : Set Site} (a : A.Countable) (t : T.Countable) (d : Disjoint A T) :
    ∃ u : Site ↪ Site, {s | u s ≠ s}.Countable ∧ (∀ s ∈ A, s = u s) ∧ ∀ s, u s ∉ T := by
  classical
  obtain ⟨F, c, i, e⟩ := exists_infinite (a.union t)
  have := (t.union c).to_subtype
  obtain ⟨f⟩ : Nonempty (↥(T ∪ F) ↪ F) := (nonempty_embedding_nat _).map (·.trans i.natEmbedding)
  rw [Set.disjoint_left] at d e
  obtain ⟨u, p, q⟩ : ∃ u : Site → Site, (∀ s h, u s = f ⟨s, h⟩) ∧ ∀ s ∉ T ∪ F, u s = s :=
    ⟨fun s => if h : s ∈ T ∪ F then f ⟨s, h⟩ else s, fun _ h => dite_eq_left h, fun _ h => dite_eq_right h⟩
  have into s (h : s ∈ T ∪ F) : u s ∈ F := p s h ▸ Subtype.prop _
  have inj s s' (h : s ∈ T ∪ F) (h' : s' ∈ T ∪ F) (k : u s = u s') : s = s' :=
    congrArg Subtype.val (f.injective (Subtype.ext ((p s h).symm.trans (k.trans (p s' h')))))
  clear p f
  exact ⟨⟨u, fun s s' k => by grind⟩, (t.union c).mono fun s => not_imp_comm.1 (q s), fun s m => (q s (by grind)).symm, fun s => show u s ∉ T by grind⟩

theorem eventually_preFactor [HasCopies L] {E : L.Sub Unit} (n : Neutral E) (lt : E < ⊤) :
    ∀ᶠ S in Site.large, Nonempty (RiemannRochFamily.PreFactor S E ⊤) := by
  have pos : 0 < 1 - rk E := by simpa using rk_strictMono lt
  obtain ⟨N, big⟩ := exists_nat_ge (1 / (1 - rk E))
  rw [div_le_iff₀ pos] at big
  obtain ⟨A, a, oE⟩ := exists_on E
  obtain ⟨R, nR : Neutral R, oR, r⟩ := (ample (F := constants L) le_rfl).exists_rk (t := 1 - (N * (1 - rk E))⁻¹) a
    (sub_nonneg.2 (inv_le_one_of_one_le₀ big)) (sub_le_self _ (by positivity))
  replace r : N * (1 - rk R) * (1 - rk E) = 1 := by rw [r, sub_sub_cancel, mul_right_comm, mul_inv_cancel₀ (by linarith)]
  obtain ⟨p, np, ker⟩ := exists_ker (B := (E ⊔ R).pow (Fin N)) (by in_class) (by
    have := rk_sup_pow (On.indep_compl oE oR); simp at this; simp [this]; linarith)
  obtain ⟨T, sub, t, oR⟩ := On.exists_countable oR
  obtain ⟨u, few, fix, miss⟩ := exists_hotel a t (Set.subset_compl_iff_disjoint_left.1 sub)
  have indep {ι : Type} [Finite ι] (X : L.Sub ι) : Indep (along u X) R := (On.indep_compl oR (on_along (on_univ X) fun s _ => miss s)).symm
  have rank {ι : Type} [Finite ι] (X : L.Sub ι) : (1 - rk E) * rk (press p (along u X)) = exc X (E.pow ι) := by
    have e := excess_sup_pow₂ (indep X) (indep (E.pow ι))
    rw [Emb.excess_hom_eq, Lax.map_pow, along_self oE fix] at e
    rw [rk_press ker, show exc (along u X) ((E ⊔ R).pow ι) = _ from .trans (by simp only [exc, pow_sup]; congr 2; order) e, Nat.card_fin]
    linear_combination exc X (E.pow ι) * r
  have I : Induces ⊤ E ⊤ fun X => press p (along u X) := by
    refine ⟨trivial, trivial, lt, fun _ _ l => ?_, fun _ => by simp [rank, excess_eq_rank_sub_rank_inf₂], fun f X _ _ => by rw [Hom.map_map, press_map]⟩
    rw [← map_le_iff] at l ⊢; rw [← press_map, ← Hom.map_map]; exact pack_mono (left_mono ((along u).mono l))
  filter_upwards [Site.eventually_subset few, eventually_on p.graph, eventually_on E] with S few op oE
  have off s (m : s ∉ S) : u s = s := not_not.1 (mt (@few s) m)
  refine ⟨{
    down := ⟨fun X => press p (along u X), I.eq_top trivial le_top, I.eq_bot trivial bot_le, I.le_comap trivial trivial⟩
    down_induced X := by rw [sup_comm]; exact I.induced trivial
    down_sup _ := I.sup trivial trivial
    down_comap f _ := I.comap f trivial
    rk_down X := by simp [← rank, pos.ne']
    down_off {ι _ X} o := ?_
    ht_down {ι _ X} b := ?_
    down_perm {ι _ g} X e := ?_ }⟩
  · have b' := (bundle_along (u := u)).2 b
    have s := Bdl.sup b' (Bdl.pow (κ := ι) nR.1)
    have q := Neutral.packAlong (κ := ι) np
    refine ⟨Bdl.pack q.1 (Bdl.left b'), ?_⟩
    change ht (press _ _) ≤ _
    grw [← press_sup ker (pow_mono le_sup_right), press, pack, ht_map_le _ (Bdl.inf q.1 (Bdl.comap (Bdl.left s))), inf_comm,
      ht_inf_neutral (Bdl.comap (Bdl.left s)) q, ht_comap_le _ (Bdl.left s), ht_left s, ht_sup_pow b' nR.1 (indep X), nR.2, ht_along b]
    simp only [rk_top, Nat.card_unique, Nat.cast_one, le_div_iff₀ pos, Nat.card_fin]; linear_combination ht X * r
  · have e := rank X
    change press _ _ = X
    rw [along_self o fun s m => (off s m).symm] at e ⊢
    rw [exc_pow_eq_rk_mul_one_sub (On.indep_compl oE o).symm, mul_comm] at e
    exact eq_of_le_of_rk_le (press_le (On.indep_compl op o)) (mul_right_cancel₀ pos.ne' e).ge
  · have comm s : u (g s) = g (u s) := by 
      by_cases m : s ∈ S
      · rw [e s m, e _ (by_contra fun n => n ((u.injective (off _ n)).symm ▸ m))]
      · rw [off s m, off (g s) fun n => m (by rwa [g.injective (e _ n)] at n)]
    change press _ _ = perm g (press _ _)
    rw [press, press, Hom.map_pack, Hom.map_packAlong, On.fixed op e, Lax.map_left, perm_eq_along, perm_eq_along,
      along_along (w := u.trans g.toEmbedding) (on_univ X) fun s _ => comm s, along_along (u := g.toEmbedding) (v := u) (w := u.trans g.toEmbedding) (on_univ X) fun s _ => rfl]

end GaussianFoundations.Points.Closed
