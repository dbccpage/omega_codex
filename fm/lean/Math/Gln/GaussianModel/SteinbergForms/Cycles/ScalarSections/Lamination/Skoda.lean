import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.Axioms
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.IndexGrading
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SkodaComplex

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Function Finset SteinbergForms.Frame
open SteinbergRankThree (AdicField)
open SteinbergForms.Lam.Graphs (edges back)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Variety K 𝔾 Lam.Point} {V E I : Type} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [LinearOrder I] {F : Twigs 𝔾 V E I} {T : V → Frame K 𝔾 Lam.Point} {κ η : ℝ} {t τ : Width}
  {D : Marks V E I} {W : Set 𝔾} {j : ℕ} {R : Minors.Roots K V} {g : V → 𝔾} {ψ : Cell 𝔾}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem unit_change (T' : V → Frame K 𝔾 Lam.Point) : (∏ v, (T v).unit) / (∏ v, (T' v).unit) * F.unit T' τ = F.unit T τ := by
  simp only [Twigs.unit, prod_mul_distrib, ← mul_assoc, div_mul_cancel₀ _ (prod_pos fun v _ => (T' v).unit_pos).ne']

theorem isIdeal_null (F : Forest 𝔾 V E) : IsIdeal (null R (edges F) (cells g F)) :=
  ⟨(Lam.Graphs.isForest_edges F).full_jointKer .., fun f _ => times_mem_null (isTimes f) (by simp [F.edge_source_ne_target])⟩

namespace Marks.Fits

variable (d : D.Fits S.toFrames F T W τ j)

@[simps] def join (ψ : Cell 𝔾) : Forest 𝔾 V (Option E) := ⟨(·.elim D.M F.src), (·.elim D.N F.tip), (·.elim ψ F.cell),
  by simp [Option.injective_iff, comp_def, F.injective, (d.root (.inr rfl)).1],
  let ⟨e, l⟩ := F.depth; ⟨update (e · + 1) D.M 0, by simp [Option.forall, d.ne.symm, (d.root (.inl rfl)).1]; grind⟩⟩

theorem update_join_zero_none (ψ) : (d.join 0).put none ψ = d.join ψ := by simp only [join, Forest.put]; congr 1; ext1 (_ | _) <;> simp

theorem relations_join_insertNone (T : V → Frame K 𝔾 Lam.Point) (a : Finset E) : (d.join ψ).forestDiagonalSum T a.insertNone = (T D.M).D (T D.N) ψ ⊔ F.forestDiagonalSum T a := by
  simp [Forest.forestDiagonalSum, insertNone, comp_def, Forest.diag]

theorem load_join (v) : (d.join ψ).load v = F.load v + if v = D.M ∨ v = D.N then ψ.peak else 0 := by
  simp only [Forest.load, sum_filter, Fintype.sum_option, add_comm (∑ _, _), eq_comm (a := v)]; congr!

theorem null_join {φ} (l : φ ≤ ψ) : null R (edges F.toForest) (cells g F.toForest) ≤ null R (edges (d.join ψ)) (cells g (d.join ψ)) ∧
    null R (edges (d.join ψ)) (cells g (d.join ψ)) ≤ null R (edges (d.join φ)) (cells g (d.join φ)) :=
  ⟨null_mono some (by simp), null_mono id (by simpa [Option.forall])⟩

def ideal (R : Minors.Roots K V) (g : V → 𝔾) (γ : Cell 𝔾) (a : Option ℕ) (j : ℕ) : R.pi.Sub :=
  a.elim (null R (edges F.toForest) (cells g F.toForest)) fun a => null R (edges (d.join (((a + j : ℕ) : ℝ) • γ))) (cells g (d.join (((a + j : ℕ) : ℝ) • γ)))

theorem isIdeal (γ a j) : IsIdeal (d.ideal R g γ a j) := by cases a <;> exact isIdeal_null _

theorem small {X : Shape 𝔾} (s : X.hi.supp ⊆ S.nhd) (f : ∀ e, S.Small (F.cell e)) (c : ℝ) (m) : ∀ e, S.Small ((d.join (c • τ • X.γ m)).cell e) :=
  Option.forall.2 ⟨⟨1, 1, .inl fun u k => by simpa using s (Cell.supp_subset (X.γ_le m) (Cell.supp_scale_subset _ _ (Cell.supp_smul_subset _ _ k)))⟩, f⟩

theorem tower (h : IsLam S) (Y : Tower T κ) (f : F.Fits S.toFrames T η t) (thin : S.bound * η ≤ κ) {X : Shape 𝔾} (s : X.hi.supp ⊆ S.nhd) {m α} {a : Option ℕ}
    (l : a.getD 0 ≤ j) (st : D.Steps F T (τ • X.γ m) α a) {x : I → _} (r : ∀ i, Raises (d.ideal Y.R Y.g (τ • X.γ m) a) (F.step T κ i) (D.order i) (x i)) :
    Y.Ideal F (fun i _ => x i) (D.range F T α) (D.power T (τ • X.γ m) a) fun s => d.ideal Y.R Y.g (τ • X.γ m) a (0 + ∑ i ∈ s, D.order i) := by
  suffices ∀ s, _ ∧ _ from ⟨fun _ => (d.isIdeal ..).full, d.on_power T _ a, (this · |>.1), (this · |>.2), st _, stable_of_raises r ..⟩
  intro y
  have w := Y.wide h f thin y
  obtain _ | a := a
  · simp only [power, Option.elim, bot_sup_eq]; exact ⟨h.sub_null f.small _ w.wide, h.pure.pure w⟩
  have e {v} (o : v = D.M ∨ v = D.N) : framesAt (Y.corner F y) Y.g v = T v := by rw [Y.frames_corner]; simp [Twigs.mix, d.colour o]
  replace w : (d.join (((a + ∑ i ∈ y, D.order i : ℕ) : ℝ) • τ • X.γ m)).Wide S.toFrames (framesAt (Y.corner F y) Y.g) := ⟨w.1, d.small s f.small _ m, fun v => by
    rw [load_join]; split; exacts [e ‹_› ▸ d.peak_le X m l y ‹_›, (add_zero (F.load v)).symm ▸ w.wide v]⟩
  simp only [power, ideal, Option.elim, zero_add, ← e (.inl rfl), ← e (.inr rfl), ← d.relations_join_insertNone]
  exact ⟨h.sub_null w.small _ w.wide, fun v _ => h.pure.pure w v _⟩

end Marks.Fits

theorem IsLam.skoda (h : IsLam S) (slides : S.Slides) : S.Skoda := fun O o => (h.exists_equations (inter_mem o S.nhd_mem)).imp fun X ⟨supp, eqs⟩ => by
  rw [Set.subset_inter_iff] at supp
  refine ⟨supp.1, fun I _ _ n ε ε₀ => ?_⟩
  obtain rfl | n₀ := n.eq_zero_or_pos
  · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ V _ _ _ _ D _ _ _ _ c => (c.not_gt (Fintype.card_pos_iff.2 ⟨D.M⟩)).elim
  have b₁ := S.one_le_bound; have n₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n₀
  let l := Fintype.card I
  let size (d : Option I → ℕ) : ℝ := (1 + ∑ i, d i : ℕ) * (S.bound * n)
  obtain ⟨L, δ, δ₀, index⟩ := eventually_index (K := K) l (l + 4) (fun d => (((2 * n + 1) * size d) ^ (2 * 𝔾.m)) ^ n) (half_pos ε₀)
  obtain ⟨N, big⟩ := exists_nat_ge (size fun _ => L)
  have N₁ : (1 + ∑ _ : Option I, L) * n ≤ N := Nat.cast_le (α := ℝ).1 (by grw [← big, Nat.cast_mul]; simp only [size]; grw [← b₁, one_mul])
  have N₂ : n ≤ N := (Nat.le_mul_of_pos_left n (by simp)).trans N₁
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt (half_pos ε₀) (((n : ℝ) ^ (2 * 𝔾.m)) ^ n)
  obtain ⟨κ, choice, κ₀, κ₁⟩ := ((h.eventually_choice (n + l) e₀).and (eventually_mul_lt 2 one_pos)).exists
  filter_upwards [eqs (l + 1) N _ (half_pos δ₀)] with m eqs
  filter_upwards [eqs, X.eventually_steps m n] with W eqs steps
  obtain ⟨θ, eqs, θ₀⟩ := (eqs.and self_mem_nhdsWithin).exists
  filter_upwards [choice, steps, eventually_mul_lt n θ₀, eventually_mul_lt S.bound κ₀] with η choice steps ⟨η₀, η₁⟩ ⟨_, η₂⟩ V E _ _ F D T τ a b cV f d ab hi k lt ζ ζ₀
  classical
  have τ₀ := d.pos; have τ₁ := τ₀.le; have U := F.unit_nonneg (T := T) τ₁
  obtain ⟨Y⟩ := h.nonempty_tower f.1.1 ⟨κ₀, by linarith⟩
  let J := d.ideal Y.R Y.g (τ • X.γ m)
  let v (i : Option I) : V → Width := i.elim (fun _ => (S.bound * n) • τ) (F.step T κ)
  let r (i : Option I) := i.elim 0 D.order
  let Z (i) : Y.R.pi.Sub := if D.order i = 0 then ⊤ else Lam.Edge.ker ⟨.inl (F.tip (D.fst i)), F.tip (D.snd i)⟩ Y.R.pi.toCuts
    (SetLike.coe (back Y.g (F.tip (D.fst i)) (F.tip (D.snd i)) ((D.order i : ℝ) • τ • X.α m)))
  have comm (c : ℝ) (ψ : Cell 𝔾) : τ • c • ψ = c • τ • ψ := Cell.scale_comm ..
  have dom : F.base T κ ∈ (mod S Y.R Y.g F.toForest).dom := Y.base_mem h f η₂.le
  have less (u) : (1 - κ) • (T u).width ≤ (n : ℝ) • τ := (smul_le_of_le_one_left (width_pos _).le (by linarith)).trans (f.width_le u)
  have free (i) : (cox Y.R).Free (i.elim .univ fun i => within σ (F.tips i)) (v i) := by
    cases i; exacts [free fun _ => .inr (τ₀.smul (by positivity)), free_step Y.R (by linarith) _]
  have r₁ (i) : r i ≤ n := by cases i; exacts [n.zero_le, (single_le_sum_of_canonicallyOrdered (f := D.order) (mem_univ _)).trans (le_of_add_le_right hi)]
  have lower (c : Option I → ℕ) (u) : F.base T κ u + S.bound • (c none * n) • τ ≤ (F.base T κ + ∑ i, c i • v i) u := by
    grw [Pi.add_apply, ← single_le_sum (f := fun i => c i • v i) (fun i _ => nsmul_nonneg (free i).nonneg _) (mem_univ none) u]
    exact le_of_eq (by simp only [v, Pi.smul_apply, Option.elim]; module)
  have upper (c : Option I → ℕ) (u) : (F.base T κ + ∑ i, c i • v i) u ≤ size c • τ := by
    have t : (n : ℝ) • τ ≤ (S.bound * n) • τ := by grw [← b₁, one_mul]
    have w := (congrFun (F.base_add T κ) u).trans_le ((f.width_le u).trans t)
    have s := sum_nonneg (s := univ) fun i _ => (free (some i)).nonneg
    grw [Pi.add_apply, Finset.sum_apply, (le_add_of_nonneg_right (s u)).trans w, sum_le_sum (f := fun i => (c i • v i) u) (g := (c · • (S.bound * n) • τ)) fun i _ => nsmul_le_nsmul_right (by
      cases i; exacts [le_rfl, (single_le_sum (fun i _ => (free (some i)).nonneg) (mem_univ _) u).trans ((le_add_of_nonneg_left (dom u).1.le).trans w)] : v i u ≤ _) _,
      ← sum_smul]
    exact le_of_eq (by simp only [size]; module)
  have inside (c : Option I → ℕ) := upper_dom (le_add_of_nonneg_right (sum_nonneg (s := univ) fun i _ => nsmul_nonneg (free i).nonneg (c i))) dom
  have order {c : Option I → ℕ} {p} (k : ∀ i, c (some i) ≤ p) : ∑ i, c i * r i ≤ p * ∑ i, D.order i := by
    simpa [r, mul_sum] using sum_le_sum fun i _ => Nat.mul_le_mul_right _ (k i)
  have ex (i : Option I) : ∃ q : Fin (l + 1) → functions σ V, (∀ c, Raises (J (some 0)) (v i) (r i) (q c) ∧ ∀ i' ∈ i, q c ∈ within σ (F.tips i') ∧ ∀ w,
      ∀ s ∈ coxTopSubspace Y.R w, ((∀ u, (w u).Pos) → (cox Y.R).act (q c) s = 0 → s = 0) ∧ (cox Y.R).act (q c) s ∈ Z i') ∧ ∀ c ≤ fun _ => L,
        (∀ k, c (some k) + i.elim 0 (fun _ => l + 4) ≤ c none + 1) → ∀ p ≤ b.getD a, ∀ k ≤ (l : ℤ), idealCoh (J (some p)) (J none) (fun _ => v i) (fun _ => r i) q
          (F.base T κ + ∑ i, c i • v i) (∑ i, c i * r i) k ≤ .ofReal (δ / 2 * F.unit T τ) := by
    by_cases z : r i = 0
    · obtain ⟨q, p, reg⟩ := Cox.exists_regular (J := Fin (l + 1)) (fun _ => free i) (((Set.countable_range fun j : ℕ =>
        mod S Y.R Y.g (d.join ((j : ℝ) • τ • X.γ m))).insert (mod S Y.R Y.g F.toForest)).insert (mod S Y.R Y.g (F.sub fun _ => False)))
        (by rintro _ (rfl | rfl | ⟨j, rfl⟩) <;> apply h.good; exacts [fun e => e.2.elim, f.small, d.small supp.2 f.small _ m]) univ
      have raises (a c) := raises_zero (d.isIdeal (R := Y.R) (g := Y.g) (τ • X.γ m) a) (p c).2
      rw [z]
      refine ⟨q, fun c => ⟨raises _ c, ?_⟩, fun c _ wide a' le k hk => ?_⟩
      · rintro i rfl; exact ⟨(p c).1, fun w s m => ⟨fun p => injective_of_reg 
          ((isMod (F := F.sub fun _ => False)).cuts_empty _ q ▸ reg _ (.inl rfl) ∅ (by simp) c (by simp) (by simp)) p m,
          by simp [Z, show D.order i = 0 from z]⟩⟩
      have top : IsIdeal (⊤ : Y.R.pi.Sub) := ⟨.top, by simp⟩
      have zero {B} (b : IsIdeal B) (w k) := idealCoh_eq (r := fun _ => 0) (fun c => top.raises (p c).2) b w 0 k
      refine (idealCoh_exact (fun c => top.raises (p c).2) (raises none) (raises _) (fun _ => (d.null_join le_rfl).1) le_top _ _ k).1.trans ?_
      simp only [idealCoh, sum_const_zero, inf_top_eq] at zero ⊢
      rw [zero (d.isIdeal ..), zero (d.isIdeal ..)]
      refine (add_eq_zero.2 ⟨(reg _ (.inr (.inl rfl))).cubeCohomDim_eq_zero_of_lt_card (h.good f.small) (p · |>.2) (inside c) (by simp; omega),
        (reg _ (.inr (.inr ⟨_, rfl⟩))).cubeCohomDim_eq_zero_of_lt_card (h.good (d.small supp.2 f.small _ m)) (p · |>.2) (fun u => ⟨(inside c u).1, ?_⟩) (by simp; omega)⟩).trans_le bot_le
      rw [d.load_join]; split <;> rename_i mark
      swap; exact (add_zero (F.load u)).symm ▸ (inside c u).2
      grw [← lower, Twigs.base, ite_eq_left (d.colour mark), ← (d.root mark).2, ← smul_add, add_assoc, ← add_nsmul, ← comm, X.peak_smul τ₀ (X.γ_le m)]
      grw [order fun k => le_of_add_le_left (wide k), le, add_one_mul, Nat.mul_le_mul_left (c none) (le_of_add_le_right hi)]; omega
    obtain _ | i := i
    · exact (z rfl).elim
    obtain ⟨mem, eM, eN⟩ := d.pair z
    have m₁ := (mem _).2 (.inl rfl); have m₂ := (mem _).2 (.inr rfl)
    have ev : v i = Pi.single (F.tip (D.fst i)) ((1 - κ) • (T (F.tip (D.fst i))).width) + Pi.single (F.tip (D.snd i)) ((1 - κ) • (T (F.tip (D.snd i))).width) :=
      sum_eq_add_of_mem _ _ m₁ m₂ (ne_of_apply_ne F.src (eM ▸ eN ▸ d.ne)) fun e k n => (((mem e).1 k).elim n.1 n.2).elim
    have wide {e} (k : e ∈ F.edges i) : (1 - κ) • (T (F.tip e)).width ∈ Set.Icc ((S.bound * D.order i / 2) • τ) ((N : ℝ) • τ) := ⟨by
      have := (T (F.tip e)).width_pos.le
      grw [← show 2⁻¹ ≤ 1 - κ by linarith, ← d.wide k]; exact le_of_eq (by module), by grw [less, N₂]⟩
    obtain ⟨q, p, key⟩ := eqs V _ _ Y.R Y.g (d.join 0) none (D.fst i) (D.snd i) (F.thin.map .some) (F.tips i) τ _ _ (D.order i) (cV.trans N₂) τ₀
      (mem_Icc.2 ⟨Nat.pos_of_ne_zero z, (r₁ i).trans N₂⟩) (Option.forall.2 ⟨⟨⟨1, 1, by simp⟩, d.ne.symm⟩, fun e => ⟨f.small e, (d.root (.inl rfl)).1 e⟩⟩) (by simp)
      (mem_map_of_mem _ (F.subset i m₁)) (mem_map_of_mem _ (F.subset i m₂)) eM eN (forall_mem_map.2 fun e k =>
        ⟨Option.forall.2 ⟨((d.root (.inl rfl)).1 e).symm, F.leaf k⟩, d.supp k, (f.peak_le k).1.trans (by grw [f.width_le, smul_smul, mul_comm, η₁])⟩)
      (Set.pair_subset ⟨⟨_, m₁⟩, rfl⟩ ⟨⟨_, m₂⟩, rfl⟩) (Set.pair_subset (wide m₁) (wide m₂))
    simp only [ideal, d.update_join_zero_none, comm, Marks.Fits.join_tip, Option.elim, ← ev] at p key
    have raises (a c) : Raises (J (some a)) (v i) (r i) (q c) := ⟨(p c).2.1, fun x y => by
      simpa only [J, Marks.Fits.ideal, Option.elim, ← add_assoc] using! ((p c).2.2 _ _ x).2.1 _ y⟩
    refine ⟨q, fun c => ⟨raises 0 c, ?_⟩, fun c cL far a' le k hk => (idealCoh_eq (raises _) (isIdeal_null _) ..).trans_le ?_⟩
    · rintro _ ⟨⟩; exact ⟨(p c).1, fun w s m => ((p c).2.2 w s m).imp_right fun k => by simpa only [Z, show ¬D.order i = 0 from z, ite_false] using! k.2⟩
    have bound := (order (c := c) (p := c none - (l + 3)) fun k => by have := far k; simp only [Option.elim] at this; omega).trans (Nat.mul_le_mul_left _ (le_of_add_le_right hi))
    convert! key (a' + ∑ i, c i * r i) ?_ (F.base T κ + ∑ i, c i • v i) (fun u => ⟨?_, (upper c u).trans ?_⟩) k (by omega) using 2
    · simp only [J, r, Marks.Fits.ideal, Option.elim, sum_const, add_assoc, smul_eq_mul]
    · exact funext fun _ => le_antisymm (null_mono (⟨some ·, nofun⟩) (by simp)) (null_mono (fun e => e.1.get (Option.ne_none_iff_isSome.1 e.2)) (by simp [Option.forall]))
    · simp [Twigs.unit, Y.unit_eq]
    · grw [← N₁, add_mul, one_mul, sum_mul, le, le_of_add_le_left hi]; gcongr with i; exacts [cL i, r₁ i]
    · grw [← lower, ← (dom u).2, ← smul_add, d.load_join, Cell.peak_zero, ite_self, add_zero, ← Nat.cast_smul_eq_nsmul ℝ]
      gcongr _ • (_ + ?_ • _); norm_cast
      grw [bound, le, le_of_add_le_left hi, show D.order i ≤ n from r₁ i]
      obtain ⟨p, e⟩ := Nat.exists_eq_add_of_le (show l + 3 ≤ c none by have := far i; simp only [Option.elim] at this; omega)
      rw [e, Nat.add_sub_cancel_left]; linarith only [n₀]
    · grw [← big]; simp only [size]; gcongr with i; exact cL i
  choose q good koszul using ex
  have raises (a i c) : Raises (J a) (v i) (r i) (q i c) := by
    obtain _ | a := a
    exacts [(isIdeal_null _).raises (good i c).1.1, by simpa only [J, Marks.Fits.ideal, Option.elim, zero_add] using! (good i c).1.shift a]
  obtain ⟨x, span, le⟩ := index (J := (J <| ![some a, b] ·)) (w := F.base T κ) (U := .ofReal (F.unit T τ)) (fun _ => d.isIdeal _ _) (fun _ => raises _) fun c cL => by
    simp only [← ENNReal.ofReal_mul' U, Matrix.cons_val]
    constructor
    · obtain ⟨T', wide, w, s⟩ := h.exists_size f.small (inside c)
      refine (quot_mono le_rfl (by cases b; exacts [le_rfl, (d.null_join le_rfl).1])).trans
        (((isMod (S := S) (g := Y.g) (F := F.toForest)).ofReal_size _).ge.trans (ENNReal.ofReal_le_ofReal ?_))
      simp only [s, Y.unit_eq]
      grw [F.excess_le_unit wide (fun _ => f.supp) τ₀ cV (c := size c) (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 le_self_add) (one_le_mul_of_one_le_of_one_le b₁ n₁))
        fun u => (w.le u).trans (upper c u)]
      · rw [mul_left_comm, unit_change]
      · exact div_nonneg (prod_nonneg fun _ _ => (unit_pos _).le) (prod_nonneg fun _ _ => (unit_pos _).le)
    intro i wide k lt
    have t := koszul i c cL wide
    obtain _ | b := b
    · exact (t a ab k lt.le).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (half_le_self δ₀.le) U))
    refine (idealCoh_exact (raises a i) (raises none i) (raises b i) (fun _ => (d.null_join le_rfl).1)
      (fun _ => (d.null_join (Cell.smul_le_smul (by simpa using ab) _)).2) _ _ k).2.trans ?_
    grw [t a ab k lt.le, t b le_rfl _ lt, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves]
  simp only [Matrix.cons_val] at le
  have up (a i) := raises_span (d.isIdeal _ a) (free _).nonneg (Set.forall_mem_range.2 (raises a (some i))) _ (span i).1
  have tower (c) (l) := d.tower h Y f η₂.le supp.2 l (steps slides supp.2 f d c l) (up c)
  replace good (i c) := (good (some i) c).2 i rfl
  obtain ⟨y, fresh, key⟩ := choice Y (ρ := 1) (x := fun i _ => x i) (by omega) le_add_self f (τ₀.smul (by positivity)) (fun _ => ⟨⟨le_rfl, le_add_right n₀⟩, .inl rfl⟩)
    (d.range T (τ • X.α m)) (fun i _ => ⟨Submodule.span_le (p := (within σ (F.tips i)).toSubmodule).2 (Set.range_subset_iff.2 (good i · |>.1)) (span i).1, (up none i).1,
      Y.widths_corner F _ ▸ (span i).2 _ fun s m => ((good i 0).2 _ s m).1 (Y.widths_corner F _ ▸ widthsAt_pos _), Z i, by
        have e : framesAt (Y.corner F univ) Y.g = T := by rw [Y.frames_corner]; ext1; simp [Twigs.mix]
        simp only [Z, Marks.range]; split <;> rename_i z
        · exact (SteinbergRankThree.Lam.Label.Source.sub_le ..).trans ((Lam.Graphs.joint_eq _ Y.g).ge.trans ((congrArg joint e).trans_le (F.joint_le_space T i)))
        obtain ⟨-, p, q⟩ := d.pair z
        exact (Lam.Graphs.ofEdge_back _ _ (F.injective.ne (ne_of_apply_ne F.src (p ▸ q ▸ d.ne))) _).trans_le (inf_le_of_right_le congr(($e _).D ($e _) _).le),
      fun w s m => Submodule.span_induction (Set.forall_mem_range.2 fun c => ((good i c).2 w s m).2) (by rw [map_zero]; exact zero_mem _)
        (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun t _ _ k => by
          rw [Algebra.smul_def, Cox.act_mul]; simp only [Z] at k ⊢; split_ifs at k ⊢ with z
          · trivial
          obtain ⟨-, p, q⟩ := d.pair z
          exact Minors.times_mem_ker (isTimes _) (Sum.inl_injective.ne (F.injective.ne (ne_of_apply_ne F.src (p ▸ q ▸ d.ne)))) k) (span i).1⟩)
    (Marks.power_le ab) (tower a ab) (tower b (by cases b <;> simp)) ζ ζ₀
  refine ⟨{ y with rk_sub i := by simp [y.rk_sub] }, fresh, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((key k).trans ((add_le_add_left (le k lt) _).trans ?_))⟩
  grw [F.unit_smul_le τ₀ n₁ cV, mul_left_comm, ← mul_assoc, small, ← ENNReal.ofReal_mul' U,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, ← add_mul, add_halves]

end SteinbergForms.Scalar
