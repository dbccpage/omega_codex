import Gln.GaussianModel.Foundations.Integers.Minimality.LayerSorting
import Gln.GaussianModel.Foundations.MovingDivisors.Basic
import Gln.GaussianModel.Foundations.MovingDivisors.Sheaf
import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.RiemannRoch.Basic

namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve

theorem exc_inf_inf_sup_eq {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {K E : α} (l : K ≤ E) (A B : α) :
    exc (B ⊓ E) (A ⊓ E ⊔ K) = exc (A ⊓ E) (K ⊔ B) + (rk (B ⊓ E) - rk (B ⊓ K)) - (exc A K - exc A E) := by
  have := RankLattice.isModular (α := α)
  have e : exc (A ⊓ E) (K ⊔ B) = exc (A ⊓ E) (B ⊓ E ⊔ K) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sup_comm _ K, ← sup_inf_assoc_of_le _ l]; congr 2; order
  have r (A : α) := rk_sup_add_inf (A ⊓ E) K
  simp only [inf_assoc, inf_eq_right.2 l] at r
  rw [e, excess_eq_rank_sub_rank_inf₂ A, excess_eq_rank_sub_rank_inf₂ A, exc, exc, sup_left_comm]; linarith [r A, r B]

variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c]
  {P : Class L} [sub : c.IsSubfield P] {J J' : c.Point → L.Place → ℝ} {X X' S : L.Sub Unit} {m M : ℝ}

theorem exists_kernel (h : c.MovingDivIn P J) (k) : ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = c.σ.van k (J y) := by
  set D : c.Div := .of J
  have e : ∀ᶠ y : c.Point in c.generic, y (D.K k) = c.σ.van k (J y) := by
    filter_upwards [D.good, h.coe_of] with y g e using (g.apply_K k).trans (c.σ.vanLaws.congr e k)
  obtain ⟨I, i, t⟩ := h
  obtain ⟨T, n, l⟩ := MovingIn.exists_lies_family i
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  have off : ∀ᶠ y in c.generic, ∀ n, Lies c.σ.sitesᶜ (move g (I n y)) := l.mono fun y l n => Lies.mono (Lies.image (l n) g) d.subset_compl_left
  choose K p v using fun n => ((i n).move g).exists_kernel c.σ (off.mono fun _ h => h n) k
  obtain ⟨y, e', t, off, good, all⟩ := (e.and <| t.and <| off.and <| D.good.and <|
    eventually_countable_forall.2 fun n => (v n).and <| (c.eventually_dom (sub.alg (p n))).and ((i n).move g).auxiliaryTransform).exists
  have : Tendsto K atTop (𝓝 ((D.K k).left Unit)) := (y.emb.tendsto_iff (.of_forall fun n => (all n).2.1) (y.Dom.left (good.dom k))).1 <| by
    simpa only [fun n => (all n).1, PHom.map_left _ (good.dom k), e'] using c.σ.vanLaws.tendsto (fun n => ⟨(all n).2.2, off n⟩) (t.copy g) k
  refine ⟨_, ?_, e⟩
  convert P.comap (f := .pull Prod.fst) (sub.copious.closed.of_tendsto this (.of_forall p)); ext; simp

theorem sort_generic {κ : Type} [Finite κ] [Nonempty κ] {V : L.Sub κ} (v : P V) (x : c.Alg X') (s : c.Alg S) (ox : On c.σ.sitesᶜ X')
    (os : On c.σ.sitesᶜ S) (hM : 0 ≤ M) (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) :
    ∀ᶠ y : c.Point in c.generic, ∀ K E, On c.σ.sites K → On c.σ.sites E → K ≤ E →
      m * (rk E - rk K) ≤ exc (y V) ((y S).pow κ ⊔ K) + M * exc ((y X').pow κ ⊓ E) (y V) := by
  obtain ⟨R, d, n, o⟩ := On.exists_countable_family (X := fun b => cond b X' S) (S := c.σ.sitesᶜ) (by simp [ox, os])
  obtain ⟨A, a, ov⟩ := exists_on V
  obtain ⟨Φ, p, φ, off⟩ := c.C.ample.exists_packing κ ((a.union c.σ.countable).union n)
  obtain ⟨T, t, n', oφ⟩ := On.exists_countable off
  obtain ⟨g, cp, -⟩ := exists_copies ℕ n (n'.union c.σ.countable) countable_empty
    (.union_right (subset_compl_iff_disjoint_left.1 t |>.mono_left subset_union_right) (subset_compl_iff_disjoint_right.1 d))
  have pv : P (pack Φ V) := P.pack (sub.const φ) v
  have pg i := sub.copious.perm (g i) pv
  filter_upwards [c.eventually_dom x, c.eventually_dom s, c.eventually_dom (sub.alg v), c.eventually_dom (c.alg_of_const φ),
    eventually_countable_forall.2 fun i => c.eventually_dom (sub.alg (pg i))] with y dx ds dv dφ dg K E k e l
  have e' : y (pack Φ V) = pack Φ (y V) := by simp (disch := in_class) [pack, y.map_const φ]
  have ss : c.σ.sites ⊆ (T ∪ c.σ.sites) ∩ (A ∪ c.σ.sites ∪ R) := fun _ m => by simp [m]
  refine sort_layer (X := y X') (S := y S) cp p (On.inl oφ) off (y.on (o true)) (y.on (o false)) (On.mono k ss) (On.mono e ss)
    (On.inl (On.inl (y.on ov))) l hM fun n j => ?_
  obtain ⟨d, e⟩ := sorted_rel (X := fun i => perm (g i) (pack Φ V)) (Y := fun i => perm (g i) (pack Φ (y V))) (j := n)
    (fun a b => y.Dom a ∧ y a = b) (by simp) (by simp) (fun a b => ⟨y.Dom.sup a.1 b.1, by rw [PHom.map_sup _ a.1 b.1, a.2, b.2]⟩)
    (fun a b => ⟨y.Dom.inf a.1 b.1, by rw [PHom.map_inf _ a.1 b.1, a.2, b.2]⟩) (fun i _ => ⟨dg i, by rw [y.map_perm, e']⟩) j
  rw [← e, y.emb.exc_apply_apply d ds, y.emb.exc_apply_apply dx d]; exact h _ (P.sorted fun i _ => pg i)

theorem layer (j' : c.MovingDivIn P J') (j : c.MovingDivIn P J) (x : c.Expr X) (x' : c.Alg X') (s : c.Alg S) (ox : On c.σ.sitesᶜ X)
    (ox' : On c.σ.sitesᶜ X') (os : On c.σ.sitesᶜ S) (r : rk X' = rk X) (hM : 0 ≤ M) (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) :
    ∀ᶠ y : c.Point in c.generic, ∀ G, c.Regular G → J' y ≤ᵐ[volume] G → G ≤ᵐ[volume] J y →
      m * ∫ v, (J y - G) v ≤ excMod (J y - J' y) X (y S) + M * excMod (J y - G) X (y X') := by
  choose K p e using exists_kernel j
  choose K' p' e' using exists_kernel j'
  have γ k := sub.const (c.σ.const_Γ k (sheaf X))
  have dom {ι : ℕ → Type} [∀ k, Finite (ι k)] {K : ∀ k, L.Sub (ι k)} (p : ∀ k, P (K k)) :=
    eventually_countable_forall.2 fun k => c.eventually_dom (sub.alg (p k))
  have b := c.isBundle_of_expr x
  have d := c.σ.dom_sheaf (c.C.regular_of_expr x) ox
  have laws := c.σ.vanLaws
  filter_upwards [eventually_countable_forall.2 fun k => sort_generic (V := c.σ.Γ (k + 1) (sheaf X) ⊓ (K' _).left Unit ⊔ (K _).left Unit)
    (by in_class) x' s ox' os hM h, eventually_countable_forall.2 e, eventually_countable_forall.2 e', dom p, dom p', dom γ, j.regular, j'.regular,
    c.eventually_dom x'] with y key e e' dp dp' dγ j j' dx G g l' l
  have lay {G Y} (g : c.Regular G) (l : G ≤ᵐ[volume] J y) (o : On c.σ.sitesᶜ Y) k :=
    (laws.layer d (y.const Y) (y.on o) g j l k).trans_eq (excMod_eq (j.integrable.sub g.integrable) (l.mono fun _ => sub_nonneg.2) b (y.isBundle_point_apply Y)).symm
  have lim : Tendsto (fun k : ℕ => H1 ⊥ (sheaf X) (k - ∫ v, J y v)) atTop (𝓝 0) :=
    (tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ge_of_tendsto (by simpa using ((lim.const_add (excMod (J y - G) X (y X'))).const_mul M).const_add (excMod (J y - J' y) X (y S))) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J y v)] with k pos big
  obtain ⟨n, hn⟩ := Nat.exists_add_one_eq.2 pos
  replace key := key n; rw [hn] at key
  have le {G G'} (g : c.Regular G) (g' : c.Regular G') (l : G ≤ᵐ[volume] G') : (c.σ.van k G').left Unit ≤ (c.σ.van k G).left Unit := by
    gcongr; exact c.σ.van_anti g g' l k
  have on G : On c.σ.sites ((c.σ.van k G).left Unit) := Class.left _ (laws.on k G)
  have pw (Y : L.Sub Unit) : Y.right (Fin k) = Y.pow _ := by ext; simp only [mem_right, Lin.Sub.mem_pow, Prod.forall, Unique.forall_iff]
  have rv : rk ((c.σ.van k G).left Unit) - rk ((c.σ.van k (J y)).left Unit) = ∫ v, (J y - G) v := by
    simp [laws.rk_eq g, laws.rk_eq j, big, (integral_mono_ae g.integrable j.integrable l).trans big, integral_sub j.integrable g.integrable]
  replace key := key _ _ (on _) (on _) (le g j l)
  simp (disch := in_class) only [PHom.map_sup, PHom.map_inf, PHom.map_left, e, e', y.map_const (c.σ.const_Γ ..), rv, ← pw] at key
  refine key.trans (add_le_add (((excess_sup_le₂ ..).trans ?_).trans (lay j' (l'.trans l) os k)) (mul_le_mul_of_nonneg_left ?_ hM))
  · rw [excess_eq_zero₂.2 le_sup_right, add_zero, sup_comm]
  have rx G : rk ((y X').right (Fin k) ⊓ (c.σ.van k G).left Unit) = rk ((c.σ.van k G).left Unit) * rk X := by
    rw [pw, inf_comm, rk_inf_pow (On.indep_compl (on G) (y.on ox')), y.emb.rk_eq dx, r]
  refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_inf_left _ (le j' g l')) _)).trans ?_
  rw [exc_inf_inf_sup_eq (le g j l), rx, rx, ← sub_mul, rv, integral_sub' j.integrable g.integrable]
  linarith [lay g l ox' k, laws.excess_le_lenMod d g k, laws.lenMod_le d j k, lenMod_sheaf g.nonneg b, lenMod_sheaf j.nonneg b]

end GaussianFoundations.Integers.Minimal
