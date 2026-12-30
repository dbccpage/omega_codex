import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.FunctionSpaces
import Gln.GaussianModel.Foundations.Flag.CompleteLattice
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub
variable {K : Lin} [Scalars K] {Q Q' ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {S S' : FunctionSpace K Q ι} {T : (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M}

def jointly (y : α → Q) (Y : K.Sub (α × ι)) : FunctionSpace K Q ι where
  carrier := {φ | (fun p => φ (y p.1) p.2) ∈ Y}
  zero_mem' := zero_mem Y
  add_mem' := add_mem (s := Y)
  smul_mem' c _ := SMulMemClass.smul_mem (s := Y) c

@[simp] theorem mem_jointly {y : α → Q} {Y : K.Sub (α × ι)} {φ} : φ ∈ jointly y Y ↔ (fun p => φ (y p.1) p.2) ∈ Y := .rfl

theorem iInf_through (y : α → Q) (X : α → K.Sub ι) : ⨅ a, through (y a) (X a) = jointly y (pi X) := by ext; simp

namespace IsSpace

theorem mem_values (h : IsSpace S) {y : α → Q} {w} : w ∈ values S y ↔ ∃ φ ∈ S, (fun p => φ (y p.1) p.2) = w := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned; simp [values_spanned, mem_spanned]

theorem mem_value (h : IsSpace S) {q w} : w ∈ value S q ↔ ∃ φ ∈ S, φ q = w := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned; simp [value_spanned, mem_spanned]

theorem sup (h : IsSpace S) (h' : IsSpace S') : IsSpace (S ⊔ S') := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨m, Y, B, rfl⟩ := h'.eq_spanned
  convert isSpace_spanned (fun q => (A q).fromCols (B q)) (X.prod Y)
  ext φ
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨v, a, rfl⟩, _, ⟨w, b, rfl⟩, rfl⟩; exact ⟨Sum.elim v w, mem_prod.2 ⟨a, b⟩, by ext; simp⟩
  · rintro ⟨v, a, rfl⟩; exact ⟨_, ⟨_, (mem_prod.1 a).1, rfl⟩, _, ⟨_, (mem_prod.1 a).2, rfl⟩, by ext; simp⟩

theorem inf (h : IsSpace S) (h' : IsSpace S') : IsSpace (S ⊓ S') := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨Y, e⟩ := h'.exists_preimage A
  exact spanned_inf e ▸ isSpace_spanned ..

theorem inf_jointly (h : IsSpace S) (y : α → Q) (Y : K.Sub (α × ι)) : IsSpace (S ⊓ jointly y Y) := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  rw [spanned_inf (Y := comapC (stackRows A y) Y) (by simp)]; apply isSpace_spanned

theorem _root_.SteinbergRankThree.Isogeny.Sheaf.map_spanned {A : Q → Matrix ι α ℂ} {B : Q' → Matrix κ α ℂ}
    (e : ∀ v, T (fun q => matAct (A q) v) = fun q => matAct (B q) v) (X : K.Sub α) : (spanned A X).map T = spanned B X := by
  ext; simp [mem_spanned, e]

theorem inf_through (h : IsSpace S) (y : α → Q) (X : α → K.Sub ι) : IsSpace (S ⊓ ⨅ a, through (y a) (X a)) :=
  iInf_through y X ▸ h.inf_jointly ..

theorem map (h : IsSpace S) (t : IsLocal T) : IsSpace (S.map T) := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨B, e⟩ := t.exists_matrix A
  exact map_spanned e X ▸ isSpace_spanned ..

theorem inf_comap {R : FunctionSpace K Q' κ} (h : IsSpace S) (t : IsLocal T) (r : IsSpace R) : IsSpace (S ⊓ R.comap T) := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨B, e⟩ := t.exists_matrix A
  obtain ⟨Y, k⟩ := r.exists_preimage B
  rw [spanned_inf (Y := Y) (by simp [e, k])]; apply isSpace_spanned

theorem inf_ker (h : IsSpace S) (t : IsLocal T) : IsSpace (S ⊓ T.ker) := h.inf_comap t .bot

theorem inf_through_one (h : IsSpace S) (q : Q) (X : K.Sub ι) : IsSpace (S ⊓ through q X) := by
  simpa using h.inf_through (fun _ : Unit => q) fun _ => X

theorem inf_everywhere (h : IsSpace S) (Y : K.Sub ι) : IsSpace (S ⊓ ⨅ q, through q Y) := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨s, k⟩ := exists_rows_mem A Y
  rw [spanned_inf (Y := s.inf fun q => comapC (A q) Y) fun v => by simpa using ⟨k v, fun h q _ => h q⟩]; apply isSpace_spanned

protected theorem iSup {S : α → FunctionSpace K Q ι} (h : ∀ a, IsSpace (S a)) : IsSpace (⨆ a, S a) :=
  Finset.sup_univ_eq_iSup S ▸ Finset.sup_induction .bot (fun _ a _ => a.sup) fun a _ => h a

theorem exists_blocks {n : α → ℕ} (A : ∀ a, Q → Matrix ι (Fin (n a)) ℂ) : ∃ B : Q → Matrix (α × ι) (Σ a, Fin (n a)) ℂ,
    (∀ (v : _ → K.M) q, matAct (B q) v = fun p => matAct (A p.1 q) (v ⟨p.1, ·⟩) p.2) ∧
      ∀ X : ∀ a, K.Sub (Fin (n a)), directSumFunctions (fun a => spanned (A a) (X a)) = spanned B (Lin.Sub.sigma X) := by
  classical
  let B (q) : Matrix (α × ι) (Σ a, Fin (n a)) ℂ := .of fun p k => if k.1 = p.1 then A k.1 q p.2 k.2 else 0
  have e (v : _ → K.M) (q) : matAct (B q) v = fun p => matAct (A p.1 q) (v ⟨p.1, ·⟩) p.2 := by ext; simp [B, Fintype.sum_sigma]
  refine ⟨B, e, fun X => SetLike.ext fun φ => ?_⟩
  simp only [mem_directSumFunctions, mem_spanned, e, mem_sigma]
  refine ⟨fun h => ?_, fun ⟨v, m, k⟩ a => ⟨_, m a, k ▸ rfl⟩⟩
  choose v m k using h
  exact ⟨Sigma.uncurry v, m, funext₂ fun q p => congrFun₂ (k p.1) q p.2⟩

protected theorem directSumFunctions {S : α → FunctionSpace K Q ι} (h : ∀ a, IsSpace (S a)) : IsSpace (directSumFunctions S) := by
  choose n X A e using fun a => (h a).eq_spanned
  obtain ⟨B, -, k⟩ := exists_blocks (K := K) A
  exact funext e ▸ k X ▸ isSpace_spanned ..

theorem inf_iInf (h : IsSpace S) {R : α → FunctionSpace K Q ι} (r : ∀ a, IsSpace (S ⊓ R a)) : IsSpace (S ⊓ ⨅ a, R a) :=
  Finset.inf_univ_eq_iInf R ▸ Finset.inf_induction (p := fun R => IsSpace (S ⊓ R)) (by simpa)
    (fun _ a _ b => inf_inf_distrib_left S .. ▸ a.inf b) fun a _ => r a

theorem le_through_iff (h : IsSpace S) {q : Q} {X : K.Sub ι} : S ≤ through q X ↔ value S q ≤ X := by
  simp [SetLike.le_def, h.mem_value]

theorem values_le_pi (h : IsSpace S) {y : α → Q} {X : α → K.Sub ι} : values S y ≤ pi X ↔ ∀ a, S ≤ through (y a) (X a) := by
  simp [SetLike.le_def, h.mem_values]; grind

theorem value_mono (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') (q : Q) : value S q ≤ value S' q :=
  h.le_through_iff.1 (l.trans (h'.le_through_iff.2 le_rfl))

theorem le_jointly_iff (h : IsSpace S) {y : α → Q} {Y : K.Sub (α × ι)} : S ≤ jointly y Y ↔ values S y ≤ Y := by
  simp [SetLike.le_def, h.mem_values]

theorem values_inf_jointly (h : IsSpace S) (y : α → Q) (Y : K.Sub (α × ι)) : values (S ⊓ jointly y Y) y = values S y ⊓ Y := by
  ext; simp [h.mem_values, (h.inf_jointly y Y).mem_values]; grind

theorem le_of_values_le {B B' : FunctionSpace K Q ι} {y : α → Q} (i : ∀ φ ∈ S, (∀ a, φ (y a) = 0) → φ = 0) (b : IsSpace B) (b' : IsSpace B')
    (l : B ≤ S) (l' : B' ≤ S) (v : values B y ≤ values B' y) : B ≤ B' := fun φ m => by
  obtain ⟨ψ, k, e⟩ := b'.mem_values.1 (b.le_jointly_iff.2 v m)
  exact sub_eq_zero.1 (i _ (sub_mem (l' k) (l m)) fun a => funext fun j => sub_eq_zero.2 (congrFun e (a, j))) ▸ k

theorem values_mono (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') (y : α → Q) : values S y ≤ values S' y :=
  h.le_jointly_iff.1 (l.trans (h'.le_jointly_iff.2 le_rfl))

theorem value_sup (h : IsSpace S) (h' : IsSpace S') (q : Q) : value (S ⊔ S') q = value S q ⊔ value S' q :=
  eq_of_forall_ge_iff fun X => by simp [← le_through_iff, h, h', h.sup h']

theorem values_sup (h : IsSpace S) (h' : IsSpace S') (y : α → Q) : values (S ⊔ S') y = values S y ⊔ values S' y :=
  eq_of_forall_ge_iff fun X => by simp [← le_jointly_iff, h, h', h.sup h']

theorem value_eq_map (h : IsSpace S) (y : α → Q) (a : α) : value S (y a) = (values S y).map (.pull (a, ·)) := by
  ext; simp [h.mem_value, h.mem_values]

theorem values_inf_through {β : Type} [Fintype β] (h : IsSpace S) (y : α → Q) (X : α → K.Sub ι) (z : β → Q) :
    values (S ⊓ ⨅ a, through (y a) (X a)) z =
      (values S (Sum.elim y z) ⊓ (pi X).comap (.pull fun p => (.inl p.1, p.2))).map (.pull fun p => (.inr p.1, p.2)) := by
  ext; simp [h.mem_values, (h.inf_through y X).mem_values, and_assoc]

theorem exists_separating (h : IsSpace S) : ∃ s : Finset Q, ∀ φ ∈ S, (∀ q ∈ s, φ q = 0) → φ = 0 := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  refine (exists_rows (K := K) A).imp fun s k => ?_
  rintro _ ⟨v, -, rfl⟩ z; exact funext (k v z)

variable [Ranked K]

theorem dim_jointly (h : IsSpace S) (y : α → Q) (Y : K.Sub (α × ι)) : dim (S ⊓ jointly y Y) + exc (values S y) Y = dim S := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  rw [values_spanned, excess_mapC_eq_excess_comapC, dim_spanned_inf (by simp)]

theorem rk_values_le (h : IsSpace S) (y : α → Q) : rk (values S y) ≤ dim S := by
  linarith [h.dim_jointly y ⊥, excess_bot₂ (values S y), dim_nonneg (S ⊓ jointly y ⊥)]

theorem dim_mono (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') : dim S ≤ dim S' := by
  obtain ⟨n, X, A, rfl⟩ := h'.eq_spanned
  obtain ⟨Y, e⟩ := h.exists_preimage A
  simp [← dim_spanned_inf e X, l]

theorem dim_eq_rk (h : IsSpace S) {y : α → Q} (i : ∀ φ ∈ S, (∀ a, φ (y a) = 0) → φ = 0) : dim S = rk (values S y) := by
  have e : S ⊓ jointly y ⊥ = ⊥ := le_bot_iff.1 fun φ m => i φ m.1 fun a => funext fun j => congrFun (mem_bot.1 m.2) (a, j)
  simp [← h.dim_jointly y ⊥, e]

theorem dim_sup_add_inf (h : IsSpace S) (h' : IsSpace S') : dim (S ⊔ S') + dim (S ⊓ S') = dim S + dim S' := by
  obtain ⟨s, k⟩ := (h.sup h').exists_separating
  have i (φ m) (z : ∀ q : s, φ q.1 = 0) := k φ m fun q m => z ⟨q, m⟩
  have b := h.inf_jointly ((↑) : s → Q) (values S' (↑))
  have e : S ⊓ S' = S ⊓ jointly ((↑) : s → Q) (values S' (↑)) := le_antisymm (inf_le_inf_left _ (h'.le_jointly_iff.2 le_rfl)) <|
    le_inf inf_le_left (le_of_values_le i b h' (inf_le_left.trans le_sup_left) le_sup_right (b.le_jointly_iff.1 inf_le_right))
  rw [(h.sup h').dim_eq_rk i, h'.dim_eq_rk fun φ m => i φ (Submodule.mem_sup_right m), ← h.dim_jointly ((↑) : s → Q) (values S' (↑)), e,
    h.values_sup h', exc]; ring

theorem dim_map (h : IsSpace S) (t : IsLocal T) : dim (S ⊓ T.ker) + dim (S.map T) = dim S := by
  obtain ⟨n, X, A, rfl⟩ := h.eq_spanned
  obtain ⟨B, e⟩ := t.exists_matrix A
  obtain ⟨Y, k⟩ := IsSpace.bot.exists_preimage (K := K) B
  rw [map_spanned e, dim_spanned_eq k, dim_spanned_inf (by simp [e, k])]

theorem dim_through (h : IsSpace S) (y : α → Q) (X : α → K.Sub ι) :
    dim (S ⊓ ⨅ a, through (y a) (X a)) + exc (values S y) (pi X) = dim S := iInf_through y X ▸ h.dim_jointly ..

theorem dim_through_one (h : IsSpace S) (q : Q) (X : K.Sub ι) : dim (S ⊓ through q X) + exc (value S q) X = dim S := by
  obtain ⟨n, Y, A, rfl⟩ := h.eq_spanned
  rw [value_spanned, excess_mapC_eq_excess_comapC, dim_spanned_inf (by simp)]

theorem rk_value_le (h : IsSpace S) (q : Q) : rk (value S q) ≤ dim S := by
  linarith [h.dim_through_one q ⊥, excess_bot₂ (value S q), dim_nonneg (S ⊓ through q ⊥)]

theorem eq_of_dim_le (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') (d : dim S' ≤ dim S) : S = S' := by
  obtain ⟨n, X, A, rfl⟩ := h'.eq_spanned
  obtain ⟨Y, e⟩ := h.exists_preimage A
  have k := dim_spanned_inf e X
  rw [inf_eq_right.2 l] at k
  rw [← inf_eq_right.2 l, spanned_inf e, inf_eq_left.2 (excess_eq_zero₂.1 (by linarith [exc_nonneg X Y]))]

theorem dim_sup_le (h : IsSpace S) (h' : IsSpace S') : dim (S ⊔ S') ≤ dim S + dim S' := by
  linarith [h.dim_sup_add_inf h', dim_nonneg (S ⊓ S')]

theorem dim_iSup_le {S : α → FunctionSpace K Q ι} (h : ∀ a, IsSpace (S a)) : dim (⨆ a, S a) ≤ ∑ a, dim (S a) := by
  suffices ∀ s : Finset α, IsSpace (s.sup S) ∧ dim (s.sup S) ≤ ∑ a ∈ s, dim (S a) from Finset.sup_univ_eq_iSup S ▸ (this _).2
  refine Finset.cons_induction ⟨.bot, by simp⟩ fun a s _ i => ?_
  rw [Finset.sup_cons, Finset.sum_cons]
  exact ⟨(h a).sup i.1, by linarith [(h a).dim_sup_le i.1, i.2]⟩

theorem dim_directSumFunctions {S : α → FunctionSpace K Q ι} (h : ∀ a, IsSpace (S a)) : dim (directSumFunctions S) = ∑ a, dim (S a) := by
  choose n X A e using fun a => (h a).eq_spanned
  choose Z z using fun a => IsSpace.bot.exists_preimage (K := K) (A a)
  obtain ⟨B, b, k⟩ := exists_blocks (K := K) A
  have : Lin.Sub.sigma X ⊓ .sigma Z = .sigma fun a => X a ⊓ Z a := by ext; simp [forall_and]
  rw [funext e, k, dim_spanned_eq (Z := .sigma Z) fun v => by simp [b, z, funext_iff]; exact forall_comm]
  simp [fun a => dim_spanned_eq (z a), excess_eq_rank_sub_rank_inf₂, this]

theorem dim_map_le (h : IsSpace S) (t : IsLocal T) : dim (S.map T) ≤ dim S := by linarith [h.dim_map t, dim_nonneg (S ⊓ T.ker)]

theorem dim_map_eq (h : IsSpace S) (t : IsLocal T) (i : ∀ φ ∈ S, T φ = 0 → φ = 0) : dim (S.map T) = dim S := by
  simpa [show S ⊓ T.ker = ⊥ from le_bot_iff.1 fun φ m => i φ m.1 m.2] using h.dim_map t

theorem dim_inf_comap {R : FunctionSpace K Q' κ} (h : IsSpace S) (t : IsLocal T) (r : IsSpace R) :
    dim (S ⊓ R.comap T) + dim (S.map T ⊔ R) = dim S + dim R := by
  have e := (h.inf_comap t r).dim_map t
  rw [inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap T), ← Submodule.map_inf_eq_map_inf_comap] at e
  linarith [h.dim_map t, (h.map t).dim_sup_add_inf r]

theorem dim_sub_le {R R' : FunctionSpace K Q' κ} (h : IsSpace S) (t : IsLocal T) (r : IsSpace R) (r' : IsSpace R') (l : R ≤ R') (m : S ≤ R'.comap T) :
    dim S - dim (S ⊓ R.comap T) ≤ dim R' - dim R := by
  linarith [h.dim_inf_comap t r, ((h.map t).sup r).dim_mono r' (sup_le (Submodule.map_le_iff_le_comap.2 m) l)]

theorem dist_values_le (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') (y : α → Q) : dist (values S y) (values S' y) ≤ dim S' - dim S := by
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (h.values_mono h' l y)]
  linarith [h'.dim_jointly y (values S y), h.dim_mono (h'.inf_jointly y _) (le_inf l (h.le_jointly_iff.2 le_rfl))]

theorem dist_value_le (h : IsSpace S) (h' : IsSpace S') (l : S ≤ S') (q : Q) : dist (value S q) (value S' q) ≤ dim S' - dim S := by
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (h.value_mono h' l q)]
  linarith [h'.dim_through_one q (value S q), h.dim_mono (h'.inf_through_one q _) (le_inf l (h.le_through_iff.2 le_rfl))]

variable [Complete K] {B : ℕ → FunctionSpace K Q ι}

theorem exists_limit (h : IsSpace S) (b : ∀ n, IsSpace (B n)) (m : Monotone B ∨ Antitone B) (l : ∀ n, B n ≤ S) : ∃ L, IsSpace L ∧ L ≤ S ∧
    (∀ R, IsSpace R → (∀ᶠ n in .atTop, R ≤ B n) → R ≤ L) ∧ (∀ R, IsSpace R → R ≤ S → (∀ᶠ n in .atTop, B n ≤ R) → L ≤ R) ∧
      Filter.Tendsto (fun n => dim (B n)) .atTop (nhds (dim L)) := by
  obtain ⟨s, k⟩ := h.exists_separating
  have i (φ m) (z : ∀ q : s, φ q.1 = 0) := k φ m fun q m => z ⟨q, m⟩
  obtain ⟨X, t⟩ := Flag.exists_tendsto (Y := fun n => values (B n) ((↑) : s → Q))
    (m.imp (fun m _ _ e => (b _).values_mono (b _) (m e) _) fun m _ _ e => (b _).values_mono (b _) (m e) _)
  have c := h.inf_jointly ((↑) : s → Q) X
  have e := (h.values_inf_jointly ((↑) : s → Q) X).trans (inf_eq_right.2 (le_of_tendsto' t fun n => (b n).values_mono h (l n) _))
  rw [← e] at t
  refine ⟨_, c, inf_le_left, fun R r v => ?_, fun R r u v => ?_, ?_⟩
  · obtain ⟨n, u⟩ := v.exists
    exact le_of_values_le i r c (u.trans (l n)) inf_le_left (ge_of_tendsto t (v.mono fun n u => r.values_mono (b n) u _))
  · exact le_of_values_le i c r inf_le_left u (le_of_tendsto t (v.mono fun n u => (b n).values_mono r u _))
  · rw [c.dim_eq_rk fun φ m => i φ m.1, funext fun n => (b n).dim_eq_rk fun φ m => i φ (l n m)]
    exact (continuous_rk.tendsto _).comp t

theorem exists_sup (h : IsSpace S) (b : ∀ n, IsSpace (B n)) (m : Monotone B) (l : ∀ n, B n ≤ S) : ∃ L, IsSpace L ∧ (∀ n, B n ≤ L) ∧ L ≤ S ∧
    (∀ R, IsSpace (S ⊓ R) → (∀ n, B n ≤ R) → L ≤ R) ∧ Filter.Tendsto (fun n => dim (B n)) .atTop (nhds (dim L)) := by
  obtain ⟨L, s, k, a, c, t⟩ := h.exists_limit b (.inl m) l
  exact ⟨L, s, fun n => a _ (b n) (Filter.eventually_atTop.2 ⟨n, @m n⟩), k,
    fun R r e => (c _ r inf_le_left (.of_forall fun n => le_inf (l n) (e n))).trans inf_le_right, t⟩

theorem exists_inf (b : ∀ n, IsSpace (B n)) (m : Antitone B) : ∃ L, IsSpace L ∧ (∀ n, L ≤ B n) ∧
    (∀ R, IsSpace R → (∀ n, R ≤ B n) → R ≤ L) ∧ Filter.Tendsto (fun n => dim (B n)) .atTop (nhds (dim L)) := by
  have l (n) := m (Nat.zero_le n)
  obtain ⟨L, s, -, a, c, t⟩ := (b 0).exists_limit b (.inr m) l
  exact ⟨L, s, fun n => c _ (b n) (l n) (Filter.eventually_atTop.2 ⟨n, @m n⟩), fun R r e => a R r (.of_forall e), t⟩

end IsSpace
