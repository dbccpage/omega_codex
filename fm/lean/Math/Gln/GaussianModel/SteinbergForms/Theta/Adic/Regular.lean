import Gln.GaussianModel.SteinbergForms.Theta.Adic.TaylorOperator
import Gln.GaussianModel.SteinbergForms.Theta.Adic.JetsToCoefficients

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Abelian Matrix MvPowerSeries
open SteinbergRankThree (AdicAction Ordinary ordRank ordMap)
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped ComplexOrder

variable [SteinbergRankThree.Datum] {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Finite α] {A : Torus V ι} [A.Algebraic] {y : Polarised A} {σ : Scale}
  {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] {C ν η δ w w' : ℝ}

theorem Controls.sum {κ μ ρ ρ' χ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] {P : ∀ i, Matrix (ρ i) (κ i) Cl} {B : ∀ i, Matrix (ρ' i × μ i) (κ i) Cl}
    {E : ∀ i, Matrix (μ i) (χ i) Cl} (h : Controls P B) (b : Adic.Bounded E) : Controls P fun i => .of fun (r : ρ' i × χ i) u => ∑ g, B i (r.1, g) u * E i g r.2 :=
  h.trans <| b.imp fun _ b => b.mono fun i b x ε p l r => by
    convert Adic.norm_dotProduct_le (Real.exp_nonneg _) p.le (b · r.2) fun g => l (r.1, g) using 2
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; congr! 2; ring

namespace Polarised.Lifts
variable (lift : y.Lifts C) (num : Qbar →+* Cl)
include lift

omit [IsRich K] in
theorem le_mass [Nonempty ι] (z : 0 < w) (v : 0 < ν) (l : C * ν < w) (a) : (ν / card ι / w) ^ card ι / y.size ≤ 1 - rk ((y.adic K num w).ker (a, ν)) := by
  have := Classical.decEq ι
  obtain ⟨t, l, l'⟩ := exists_between l
  obtain ⟨H, c⟩ := exists_classes A y.Λ σ (Submodule.smul_mem _ t y.real)
  let κ (i : σ) := ∀ k, Fin ⌈ν / card ι / y.weight k * σ.N i⌉₊
  let e {i} (u : κ i) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => u k
  have p k : 0 < ν / card ι / y.weight k := by have := y.weight_pos k; positivity
  have n : Sized κ (card ι) (∏ k, ν / card ι / y.weight k) := ⟨Finset.prod_pos fun k _ => p k,
    (tendsto_finsetProd _ fun k _ => (tendsto_nat_ceil_mul_div_atTop (p k).le).comp σ.tendsto_cast).congr fun _ => by simp [κ]⟩
  obtain ⟨s, S, near⟩ := lift (num := num) v l c a (t := fun i (u : κ i) => monomial (e u) 1)
    (.of (𝕜 := ⊥) (ρ := fun _ => 0) 0 (.of_forall fun _ _ => grows_monomial (by simpa using disc_one)))
  obtain ⟨R, f⟩ := n.exists_full K
  obtain ⟨b, Q, q, eq⟩ := y.exists_adic_eq K num z
  have k := (b.inside z q S c (sub_smul w t y.pol ▸ y.posDef.smul (sub_pos.2 l')) n f fun _ : Option Unit => (a, ν)).le fun _ => ⊥
  have zero : rowKer (y.rows num s (a, ν)) K R ≤ rowKer (fun _ => 1) K R := Controls.rowKer_le <| .of_rows <| near.mono fun i near u => .inr ⟨e u, funext fun u' => by
    have l : Finsupp.weight y.weight (e u) < ν * σ.N i := (weight_eq ..).trans_lt <| (Finset.sum_lt_sum_of_nonempty (g := fun _ => ν / card ι * σ.N i) Finset.univ_nonempty
      fun k _ => (lt_div_iff₀ (y.weight_pos k)).1 ((Nat.lt_ceil.1 (u k).2).trans_eq (div_mul_eq_mul_div ..))).trans_eq (by simp; field)
    have : e u = e u' ↔ u = u' := ⟨fun h => funext fun k => Fin.ext congr($h k), congrArg _⟩
    simp [rows, jetRows, l, sub_eq_zero.1 ((map_sub ..).symm.trans (near u' _ l)), coeff_monomial, this]; rfl⟩
  rw [f.rowKer_square .one, f.one] at zero
  simp only [Config.comap_comap, ← Config.rk_ker] at k
  rw [Config.ofRows_ker K R, show rowKer _ K R = ⊥ by simpa using zero, rk_bot, mul_zero, zero_add, le_sub_comm, ← eq] at k
  refine le_of_eq_of_le ?_ k
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Torus.vol_smul, size]; ring

variable (e0 : 0 < η) (d0 : 0 < δ) (big : C * (3 * η) < δ) (w0 : 0 < w) (gap : w + 5 * δ ≤ w') (v0 : 0 < ν) (thin : ν ≤ η) (a : V) (s : α → V) {o o' : α → ℝ}
  (slack : ∀ k, o' k + 2 * η ≤ o k) (Y : α → K.Sub Unit)
include e0 d0 big w0 gap v0 thin slack

theorem exchange : ∃ t ≥ w' - w - 4 * δ, ∃ (H : σ → _) (u v : σ → MvPowerSeries ι Qbar), Classes A y.Λ (t • y.pol) H ∧ Mild num (fun i (_ : Unit) => v i) ∧
    (∀ᶠ i in σ.𝒰, v i * u i = 1) ∧ ∀ {μ : σ → Type} [∀ i, Fintype (μ i)] {g : ∀ i, μ i → _}, y.Sections num H g →
    ∃ (r : σ → ℕ) (q : ∀ i, Fin (r i) → _) (R : Chart _) (G : ∀ i, Matrix (Fin (r i)) (μ i) Cl), (∀ x, IsRows (y.rows num q x)) ∧
      Sized (fun i => Fin (r i)) (card ι) (A.vol y.Λ (w' • y.pol)) ∧ Full K R ∧ Ordinary G ∧
      let c := Config.ofRows K R (y.rows num q)
      c.Equiv (y.adic K num w') ∧ c.Off Y ∧ (∀ n i, y.rows num q (a, n) i * G i = jetRows num y.weight n (fun i k => u i * g i k a) i) ∧
      ∀ E : ∀ i, Matrix (μ i) (Fin (r i)) Cl, Ordinary E → ∀ n,
        ((y.adic K num w).comap (Option.elim · (a, ν) fun k => (s k, o k))).span Y ⊓ (ordMap K R fun i => HMul.hMul (G i) (E i)).range ⊓ c.ker (a, n) ≤
          (c.comap fun k => (s k, o' k)).sol Y ⊔ c.ker (a, n + η) := by
  classical
  have p := y.weight_pos
  have w1 : 0 < w' := by linarith
  obtain ⟨S, count, on⟩ := exists_on_family Y
  obtain ⟨b⟩ := y.nonempty_basis σ w0
  obtain ⟨R, off, f⟩ := exists_full K (b.sized w0).poly (b.sized w0).nonempty count
  obtain ⟨e, low, ker⟩ : ∃ e : ∀ i, Fin (b.dim i) → ι →₀ ℕ, (∀ i k, Finsupp.weight y.weight (e i k) < ν * σ.N i) ∧
      Controls (fun i => (y.rows num (y.framed b.sec) (a, ν) i).submatrix (e i) id) (y.rows num (y.framed b.sec) (a, ν)) := by
    obtain ⟨e, c⟩ := exists_submatrix (P := y.rows num (y.framed b.sec) (a, ν)) (finite_jetRows p _ _)
    refine ⟨fun i k => if Finsupp.weight y.weight (e i k) < ν * σ.N i then e i k else 0, fun i k => ?_, .trans (.of_rows (.of_forall fun i k => ?_)) c⟩
    · dsimp only; split <;> simp [*, σ.N_pos]
    by_cases l : Finsupp.weight y.weight (e i k) < ν * σ.N i; exacts [.inr ⟨k, by ext; simp [l]⟩, .inl (by ext; simp [rows, jetRows, l])]
  obtain ⟨t, le, H, u, F, -, c, U, ⟨v, mild, inv⟩, sec, led, near⟩ := lift.exists_operator e0 d0 big w0.le (b.classes w0) (b.sections num) a (r := e)
    fun i k => (low i k).trans_le (by gcongr)
  obtain ⟨b', Q, full, eq⟩ := y.exists_adic_eq K num w1
  refine ⟨w' - t, by linarith, _, (u · a), v, sub_smul w' t y.pol ▸ (b'.classes w1).sub c, mild, inv, fun {μ _ g} G => ?_⟩
  have all := ((sec.comp fun i (q : _ × μ i) => q.1).mul (G.comp fun _ => Prod.snd)).elim ((U.comp fun _ _ => ()).mul G)
  simp only [add_sub_cancel] at all
  obtain ⟨r, q, T, qs, size, ord, rel, equiv⟩ := b'.exists_larger w1 full all
  obtain ⟨R', off', f'⟩ := exists_full K size.poly size.nonempty (count.union R.sites.countable_toSet)
  rw [Set.disjoint_union_left] at off'
  have row x i := (jetRows_mul (num := num) (ω := y.weight) (ν := Prod.snd x) (f := fun i k => q i k x.1) (g := fun i k => Sum.elim
    (fun q : (_ × _) × μ i => F i q.1.1 q.1.2 * g i q.2) (fun k => u i * g i k) k x.1) (rel i x.1)).symm
  have unit n i : y.rows num q (a, n) i * ((T i).map num).submatrix id .inr = jetRows num y.weight n (fun i k => u i a * g i k a) i :=
    Matrix.ext fun d k => congr($(row (a, n) i) d (.inr k))
  have og := ord.submatrix (fun _ => id) fun _ => Sum.inr
  refine ⟨r, q, R', _, fun _ => (qs.2 _).isRows p _, size, f', og, eq ▸ equiv R' f', Config.off_of_disjoint off'.1.symm on, unit, fun E oe n => ?_⟩
  have om := (ord.of_entries (b := fun i => .of fun (x : Fin (r i) × _ × _) (k : μ i) => num (T i x.1 (.inl (x.2, k)))) fun _ _ _ h _ _ => h ..).mul oe
  refine f.exchange f' count on off.symm off'.1.symm (Finset.disjoint_coe.1 off'.2) (P := fun k => y.rows num (y.framed b.sec) (k.elim (a, ν) fun k => (s k, o k)))
    (Q := fun k => y.rows num q (s k, o' k)) (N := y.rows num q (a, n)) (N' := y.rows num q (a, n + η))
    (M := fun i => .of fun x z => ∑ k, num (T i x.2 (.inl ((x.1, z.1), k))) * E i k z.2) (fun _ => ((b.sections num).2 _).isRows p _) (fun _ => (qs.2 _).isRows p _)
    ((qs.2 _).isRows p _) ((qs.2 _).isRows p _) ((((b.sections num).2 a).isRows p ν).1.submatrix e fun _ => id) (og.mul oe)
    (om.of_entries fun _ _ _ h x z => h (x.2, x.1, z.1) z.2) (ker.rowKer_le.antisymm (Controls.submatrix ..).rowKer_le) (fun k => ?_) ?_
    |>.trans' (by rw [← ((b.adic_equiv w0 f num).comap _).span_eq]; rfl)
  · have := ((led (s k) (o k - 2 * η)).mono (le_sub_iff_add_le.2 (slack k))).comp (fun i (x : _ × μ i) => x.1) |>.mul p ((G.2 (s k)).comp fun _ => Prod.snd)
    rw [sub_add_cancel] at this
    refine ((this.rows (Q := fun i => .of fun (x : (_ × _) × μ i) z => (y.rows num q (s k, o' k) i * (T i).map num) x.1.2 (.inl ((x.1.1, z), x.2)))
      (.of_forall fun i x => ⟨(x.1.1, x.2), x.1.2, fun z => ?_⟩)).sum oe.1).congr (.of_forall fun _ => rfl) (.of_forall fun i => Matrix.ext fun x z => ?_)
    · exact congr($(row (s k, o' k) i) x.1.2 (.inl ((x.1.1, z), x.2))).trans (by simp [jetRows, mul_comm])
    simp only [of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have k := (((leads_self₂ num y.weight n (fun i k => u i a * g i k a)).mul p mild).congr (g := fun i _ k => g i k a)
    (inv.mono fun i e _ _ => by rw [← mul_assoc, e, one_mul])).comp fun i (_ : Fin (b.dim i) × Fin (b.dim i)) => ()
  obtain ⟨𝕜, D, bd⟩ := ((b.sections num).2 a).exists_disc p ν
  have m := ((sec.2 a).and (((U.comp fun i (_ : Fin (b.dim i) × Fin (b.dim i)) => ()).smul (bd.mono fun i h x => h x.2 _ (low i x.1))).2 a)).mono
    fun _ h => (h.1.and h.2).mono fun _ h x => sub_mem (h.1 x) (h.2 x)
  refine (((k.mul_above p m (near.mono fun _ h x => h x.1 x.2)).rows (Q := fun i => .of fun (x : (_ × _) × _) z =>
    (y.rows num q (a, n + η) i * (T i).map num) x.1.2 (.inl ((x.1.1, x.2), z)) - y.rows num (y.framed b.sec) (a, ν) i (e i x.1.1) x.2 *
      (y.rows num q (a, n + η) i * (T i).map num) x.1.2 (.inr z)) (.of_forall fun i x => ⟨(x.1.1, x.2), x.1.2, fun z => ?_⟩)).mul E).congr
    (.of_forall fun i => by rw [← unit, Matrix.mul_assoc]) (.of_forall fun i => Matrix.ext fun x z => ?_)
  · simp only [of_apply, rows, row (a, n + η)]; simp only [jetRows, of_apply, low, ↓reduceIte]; split <;> simp [sub_mul]
  simp only [of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, submatrix_apply, map_apply, id, rows]
  rw [Finset.sum_comm]; congr! 2; ring

theorem fills {ν' : ℝ} (l : ν' ≤ η) : ((y.adic K num w').comap (Option.elim · (a, ν') fun k => (s k, o' k))).Fills Y
    (((y.adic K num w).comap (Option.elim · (a, ν) fun k => (s k, o k))).span Y) := by
  classical
  have p := y.weight_pos
  obtain ⟨t, le, H, u, v, c, mild, inv, h⟩ := lift.exchange num e0 d0 big w0 gap v0 thin a s slack Y
  let J (i : σ) := (finite_weight_lt p (η * σ.N i)).toFinset
  obtain ⟨g, sec, near⟩ := lift (ν := 3 * η) (by positivity) (by linarith) c a <| (mild.comp fun i (_ : J i) => ()).mul (g := fun _ d => monomial d.1 1) <|
    .of (𝕜 := ⊥) (ρ := fun _ => 0) 0 (.of_forall fun _ _ => grows_monomial (by simpa using disc_one))
  obtain ⟨r, q, R, G, qs, -, f, og, equiv, off, rel, h⟩ := h sec
  have N := qs (a, η)
  have oe := N.1.submatrix (fun i (d : J i) => d.1) fun _ => id
  replace h := h _ oe 0
  have on := Config.on_span ((y.adic K num w).comap (Option.elim · (a, ν) fun k => (s k, o k))) off
  generalize Config.span _ Y = B at on h
  have zero {P : ∀ i, Matrix (ι →₀ ℕ) (Fin (r i)) Cl} (z : ∀ᶠ i in σ.𝒰, P i = 0) : rowKer P K R = ⊤ :=
    top_unique (le_trans (by simp [f.rowKer_square .zero, ker_zero_map]) (Controls.of_rows (P := fun i => (0 : Matrix (Fin (r i)) _ _)) (z.mono fun _ z _ => .inl congr($z _))).rowKer_le)
  have top := (f.preimage_rowKer N (Ordinary.one.sub (og.mul oe))).trans <| zero <| by
    filter_upwards [near, inv] with i near inv
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, rel, sub_eq_zero]; ext d k
    by_cases l : Finsupp.weight y.weight d < η * σ.N i
    swap; simp [rows, jetRows, Matrix.mul_apply, l]
    have e (x : J i) : coeff d (u i * g i x a) = if ⟨d, by simpa [J]⟩ = x then 1 else 0 := by
      have := mul_above p (u i) (near x) d (l.trans_le (by gcongr; linarith))
      rw [mul_sub, ← mul_assoc, mul_comm _ (v i), inv] at this; simpa [sub_eq_zero, coeff_monomial, Subtype.ext_iff] using this
    simp [Matrix.mul_apply, jetRows, l, e]
  rw [SteinbergRankThree.ordMap_sub R .one (og.mul oe), f.one] at top
  have m := SteinbergRankThree.on_ordMap (K := K) R fun i => HMul.hMul (G i) ((y.rows num q (a, η) i).submatrix (fun d : J i => d.1) id)
  generalize ordMap K R _ = M at top h m
  replace top : M.range ⊔ rowKer (y.rows num q (a, η)) K R = ⊤ := top_unique fun x t => Lin.Sub.mem_sup.2 ⟨M x, by simp, _, Lin.Map.mem_preimage.1 (top.ge t), by simp⟩
  rw [Config.ofRows_ker, zero (.of_forall fun _ => by ext d; simp [rows, jetRows, (weight_nonneg p d).not_gt]), inf_top_eq, zero_add] at h
  have e := (On.indep_compl (Class.HasMap.image m (On _).top) on).symm.inf_sup (On.indep_compl (on_rowKer (P := y.rows num q (a, η)) K R) on).symm
  rw [top, inf_top_eq] at e
  rw [← (equiv.comap _).fills_iff, Config.Off.fills_iff (by exact off) on]
  exact (e.le.trans (sup_le h (inf_le_right.trans le_sup_right))).trans (sup_le_sup_left ((leads_self₂ ..).mono l).controls.rowKer_le _)

theorem rk_span_le : ((w' - w - 4 * δ) / w') ^ card ι * rk (((y.adic K num w).comap (Option.elim · (a, ν) fun k => (s k, o k))).span Y) ≤
    ((y.adic K num w').comap fun k => (s k, o' k)).count Y := by
  classical
  have p := y.weight_pos
  obtain ⟨t, le, H, u, v, c, mild, inv, h⟩ := lift.exchange num e0 d0 big w0 gap v0 thin a s slack Y
  have t0 : 0 < t := by linarith
  obtain ⟨b, rfl⟩ := c.exists_basis t0
  obtain ⟨r, q, R, G, qs, size, f, og, equiv, off, rel, h⟩ := h (b.sections num)
  obtain ⟨Q, full⟩ := (b.sized t0).exists_full K
  obtain ⟨n, bot⟩ := b.exists_rowKer_eq_bot t0 full num a
  obtain ⟨k, far⟩ := exists_nat_ge (n / η)
  have ctrl : Controls (fun i => y.rows num q (a, k * η) i * G i) (y.rows num (y.framed b.sec) (a, n)) := by
    simp only [rel]
    exact ((((leads_self₂ ..).mul p mild).congr (inv.mono fun i e _ _ => by rw [← mul_assoc, e, one_mul])).mono ((div_le_iff₀ e0).1 far)).controls
  obtain ⟨E, oe, large⟩ := full.exists_range f og (qs _) ((b.sections num).2 a |>.isRows p n) ctrl bot ((b.sized t0).ratio size)
  replace h := h E oe
  have on := Config.on_span ((y.adic K num w).comap (Option.elim · (a, ν) fun k => (s k, o k))) off
  have m := Class.HasMap.image (SteinbergRankThree.on_ordMap (K := K) R fun i => HMul.hMul (G i) (E i)) (On _).top
  rw [← equiv, Config.count_eq (by exact off)]
  generalize Config.span _ Y = B at on h
  generalize Config.sol _ Y = Z at h
  set X := (ordMap K R fun i => HMul.hMul (G i) (E i)).range
  let N n := rowKer (y.rows num q (a, n)) K R
  have anti {m n} (l : m ≤ n) : N n ≤ N m := ((leads_self₂ ..).mono l).controls.rowKer_le
  have key (k : ℕ) : exc (B ⊓ X) (N (k * η)) ≤ exc Z (N (k * η)) := by
    induction k with
    | zero =>
      have : N 0 = ⊤ := top_unique (le_trans (by simp [f.rowKer_square .zero, ker_zero_map]) (Controls.of_rows (P := fun i => (0 : Matrix (Fin (r i)) _ _))
        (.of_forall fun _ d => .inl (by ext; simp [rows, jetRows, (weight_nonneg p d).not_gt]))).rowKer_le)
      simp [this, excess_eq_rank_sub_rank_inf₂]
    | succ k ih =>
      rw [Nat.cast_succ, add_one_mul]
      have l := anti (le_add_of_nonneg_right (a := k * η) e0.le)
      have h : B ⊓ X ⊓ N (k * η) ≤ Z ⊓ N (k * η) ⊔ N (k * η + η) := by rw [sup_comm, ← sup_inf_assoc_of_le _ l, sup_comm]; exact le_inf (h _) inf_le_right
      have := (excess_mono₃ h le_rfl).trans (excess_sup_le₂ _ _ (N (k * η + η)))
      simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right l, inf_idem] at this ih ⊢; linarith
  have e := (On.indep_compl m on).symm.rk_inf
  have e' := (On.indep_compl ((On _).inf m (on_rowKer (P := y.rows num q (a, k * η)) K R)) on).symm.rk_inf
  refine le_trans ?_ ((key k).trans (excess_le_rk₂ ..))
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, e, e', ← mul_sub, ← excess_eq_rank_sub_rank_inf₂, mul_comm (rk B)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ large) (rk_nonneg B)
  rw [Torus.vol_smul, Torus.vol_smul, mul_div_mul_right _ _ (A.vol_pos y.posDef).ne', ← div_pow]
  have : 0 < w' := by linarith
  gcongr; exact div_nonneg (by linarith) this.le

end SteinbergForms.Theta.Polarised.Lifts
