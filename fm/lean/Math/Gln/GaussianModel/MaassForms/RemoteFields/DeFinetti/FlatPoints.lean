import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPieces
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.FieldOfPoint

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Equiv Filter Topology GaussianFoundations.Flag Set Lin.Sub

variable {K L N : Lin} [Tensor K] [Tensor L] [Sited N] {ι κ : Type} [Finite ι] [Finite κ] {j : SitedFieldEmbedding K N} {Y : ℝ → N.Sub Unit}

def steps (Y : ℝ → N.Sub Unit) : Family (fun _ => ℝ) N := fun n t => (Y t).pow (Fin n)

theorem Part.flat_steps (U : Part j) (h : ∀ t, U.has (Y t)) : Flat j (steps Y) := by
  choose X x using h
  convert (flat_image U.σ).2 (U.flat.family (steps X))
  exacts [SitedFieldEmbedding.ext fun _ _ _ => (U.comm _).symm, funext₂ fun _ _ => by simp [steps, x]]

theorem exists_part [Complete K] [Complete N] (h : Flat j (steps Y)) : ∃ U : Part j, Complete U.F ∧ ∀ t, U.has (Y t) := by
  let F := j.range ⊔ (steps Y).field
  let _ := F.toClass.stableClassSited F.perm_mem
  let σ : SitedFieldEmbedding F.toClass.lin N := ⟨F.toClass.emb, F.toClass.incl_perm F.perm_mem⟩
  have onto {ι : Type} [Finite ι] {X : N.Sub ι} (x : F X) : ∃ Y, σ Y = X := ⟨F.toClass.toLin X x, rfl⟩
  obtain ⟨k, q⟩ := exists_fEmb_lift σ j fun _ _ X => onto (le_sup_left (a := j.range) (j.range_self X))
  refine ⟨⟨_, k, σ, Flat.generated (σ := σ) (B := steps Y) (by rwa [q]) fun _ X => by rw [q]; exact F.toClass.incl_mem X, fEmb_congr q⟩,
    F.toClass.complete_lin F.closed, fun t => onto ?_⟩
  have : F (((Y t).pow (Fin 1)).reindex finOneEquiv) := F.reindex (le_sup_right (a := j.range) (Family.mem_field (B := steps Y) 1 t))
  rwa [pow_reindex, pow_unit] at this

theorem rk_tens_piece {R : Set Site} {S : Subquot N κ} (p : Piece j R S) {g} {A : N.Sub ι} {X} (hb : S.bot = ⊥) (ht : S.top = perm g X) (r : R.Countable)
    (i : Indep A X) : rk (A.tens X) = rk (p.ψ A) * rk X := by
  obtain ⟨U, V, u, v, d, oa, ox⟩ := (i.perm g).exists_countable
  obtain ⟨k, fix, d⟩ := Site.exists_move_off v r u d.symm
  have e := p.rk_ψ (On.compl (On.image oa k⁻¹) (disjoint_left.2 fun s m ⟨t, n, q⟩ => disjoint_left.1 d n ⟨s, m, by simp [← q]⟩))
  rw [Piece.ψ_perm, Piece.ψ_perm, Emb.rk_eq, Emb.rk_eq, mul_comm] at e
  rw [← (perm g).rk_eq, ← (perm k⁻¹).rk_eq, perm_tens, perm_tens, On.fixed ox (g := k⁻¹) fun s m => k.symm_apply_eq.2 (fix s m).symm]
  simpa [Subquot.size, hb, ht] using e.symm

variable {P : Shape} {e : SitedFieldEmbedding K L} {M : Model P L}

variable (e M) in
def Over : Prop := Flat (M.i.comp e) (steps (M.Y (some 1)))

theorem isClosed_over : IsClosed {M : Model P L | Over e M} := by
  have q (M : Model P L) := flat_iff (j := M.i.comp e) (B := steps (M.Y (some 1))) (P.countable_sites {0}) fun _ t => Class.pow _ (M.on_Y t)
  simp only [Over, q]
  exact isClosed_closure.preimage (((TermValueList.continuous_restrict e fun _ t => (some 1, t)).comp Model.inducing.continuous.fst).congr
    fun M : Model P L => restrict_typeOver M.i M.family ..)

variable [Complete K]

theorem Over.norm (h : Over e M) : Over e M.norm := by
  obtain ⟨U, _, m⟩ := exists_part h
  exact U.flat_steps ((M.near _).isIn (U.σ.isometry (ι := Unit)).isClosedEmbedding.isClosed_range m)

variable [Complete L] (rK : Rich K) (rL : Rich L)
include rK rL

variable (e) in
theorem exists_cut (h : M.IsModule) {X : M.N.Sub κ} (x : M.thin.submodules h.mean X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) : ∃ c : M.Cut,
    (∀ {ι : Type} [Finite ι] {A : M.N.Sub ι}, Indep A X → rk (A.tens X) = rk (c.ψ true A) * rk X) ∧
    (∀ b {ι : Type} [Finite ι] (A B : M.N.Sub ι), c.ψ b (A ⊓ B) = c.ψ b A ⊓ c.ψ b B ∨ c.ψ b (A ⊔ B) = c.ψ b A ⊔ c.ψ b B) ∧
    ∀ U : Part (M.i.comp e), (∀ t, U.has (M.Y (some 1) t)) → U.has X → ∀ b, Over e (c.Q b) := by
  obtain ⟨R, r, ox⟩ := exists_on X
  obtain ⟨T, t, x⟩ := x
  obtain ⟨g, off⟩ := Site.exists_disjoint (r.union t) (P.countable_sites univ)
  have away A : Disjoint (g '' R) (P.sites A) := off.symm.mono (image_mono subset_union_left) (P.sites_mono (subset_univ A))
  obtain ⟨o, l⟩ := x g fun s m k => disjoint_left.1 off (P.sites_mono (subset_univ _) k) ⟨s, .inr m, rfl⟩
  replace ox := On.image ox g
  let S (b : Bool) : Subquot M.N κ := bif b then ⟨⊥, perm g X, bot_lt_iff_ne_bot.2 fun e => hb ((perm g).eq_iff.1 (by simpa))⟩
    else ⟨perm g X, ⊤, lt_top_iff_ne_top.2 fun e => ht ((perm g).eq_iff.1 (by simpa))⟩
  choose p half part using fun b =>
    exists_piece e rK rL M.flat (r.image g) (S b) (by cases b; exacts [ox, Class.bot _]) (by cases b; exacts [Class.top _, ox])
  have pos : (0 : ℝ) < Nat.card κ := (rk_bot.symm.trans_lt (rk_strictMono hb.bot_lt)).trans_le (rk_le_card X)
  refine ⟨⟨fun b => ⟨(p b).N, (p b).i, (p b).flat, fun o => (M.y o).map (p b).χ, fun o t => (p b).χ (M.Y o t),
    fun o _ _ l => ⟨(p b).χ.mono (M.near o l).1, (p b).χ.mono (M.near o l).2⟩, fun o t => (p b).on (On.inr (M.on o t)), fun o => (M.modelLawSupportedInIcc o).map _,
    fun r => by simpa using Flag.map_mono (p b).χ (M.rel r), fun Y y => ?_⟩, fun b => (S b).size / Nat.card κ, fun b => (p b).ψ,
    fun b => div_pos (S b).size_pos pos, fun C => ?_, fun b => (p b).ψ_perm, fun b => (p b).const,
    fun b o t => ((p b).off (On.compl (M.on_y o t) (away _))).symm, fun b o t => ((p b).off (On.compl (M.on o t) (away _))).symm⟩,
    fun {ι _ A} i => ?_, fun b => half b (by cases b <;> simp [S]), fun U y x b => ?_⟩
  · refine ((p b).meanOn_le (P.countable_sites _) (away _) (fun t => On.inr (M.on_one t)) (fun Z z _ _ => ?_) y).trans (one_mul _).le
    rw [one_mul]; exact sub_le_sub (M.thin.le z) (by cases b; exacts [l, by simp [S]])
  · obtain ⟨k, o⟩ := exists_on_compl (r.image g) C
    have e b := (p b).rk_ψ o; simp only [Piece.ψ_perm, Emb.rk_eq] at e
    simp only [Fintype.sum_bool, div_mul_eq_mul_div, e, ← add_div]; simp [S, pos.ne']
  · exact rk_tens_piece (p true) rfl rfl (r.image g) i
  replace x := U.has_perm g x
  obtain ⟨V, v⟩ := part b U (by cases b; exacts [x, Class.bot _]) (by cases b; exacts [Class.top _, x])
  exact V.flat_steps fun t => v _ (y t)

omit rK rL [Complete K] [Complete L] in
theorem exists_stable {Z : Set (Model P L)} (face : IsFace Model.cut Z) (m : M ∈ Z) (h : Over e M) {f : Model P L → ℝ} (r : Rising f) :
    ∃ M' ∈ Z, Over e M' ∧ f M ≤ f M' ∧ ∀ c : M'.Cut, (∀ b, Over e (c.Q b)) →
      ∀ {ι : Type} [Finite ι] {x : ∀ M : Model P L, M.N.Sub ι}, IsExpr univ x → rk (c.ψ true (x M')) = rk (x M') := by
  let C (M : Model P L) := {c : M.Cut // ∀ b, Over e (c.Q b)}
  replace face : IsFace (fun M M₁ M₂ s => ∃ c : C M, c.1.Q true = M₁ ∧ c.1.Q false = M₂ ∧ c.1.w true = s) (Z ∩ {M | Over e M}) :=
    ⟨face.closed.inter isClosed_over, by rintro _ _ _ _ ⟨c, rfl, rfl, rfl⟩ m; exact (face.mem ⟨c.1, rfl, rfl, rfl⟩ m.1).imp (⟨·, c.2 _⟩) (⟨·, c.2 _⟩)⟩
  obtain ⟨Z, l, ⟨M₀, m₀, le⟩, face, min⟩ := face.exists_minimal (f := f)
    (by rintro _ _ _ _ ⟨⟨c, _⟩, -, -, rfl⟩; exact ⟨c.pos _, by linarith [c.pos false, c.w_false]⟩)
    ⟨r.1, by rintro _ _ _ _ ⟨⟨c, _⟩, rfl, rfl, rfl⟩; simpa [c.w_false] using r.le c⟩ ⟨m, h⟩
  have mem {M} (m : M ∈ Z) (c : C M) b : c.1.Q b ∈ Z := by have := face.mem ⟨c, rfl, rfl, rfl⟩ m; cases b <;> tauto
  have key {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) (s : ℝ)
      (k : ∀ M ∈ Z, ∀ (c : C M) b, s * rk (c.1.ψ b (e M)) ≤ s * rk (e (c.1.Q b))) {M} (m : M ∈ Z) (c : C M) b :
      s * rk (e (c.1.Q b)) ≤ s * rk (c.1.ψ b (e M)) := by
    have q b : s * rk (e (c.1.Q b)) = s * rk (e M) := min (fun M => s * rk (e M)) ⟨continuous_const.mul x.continuous, by
      rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
      rw [← c.1.rk_eq, Fintype.sum_bool, ← c.1.w_false]; nlinarith [k M m c true, k M m c false, c.1.pos true, c.1.pos false]⟩ _ (mem m c b) _ m
    refine (mul_left_cancel₀ (c.1.pos b).ne'
      ((Finset.sum_eq_sum_iff_of_le fun b _ => mul_le_mul_of_nonneg_left (k M m c b) (c.1.pos b).le).1 ?_ b (Finset.mem_univ b))).ge
    simp only [q, mul_left_comm _ s, ← Finset.mul_sum, c.1.rk_eq, ← Finset.sum_mul, c.1.sum, one_mul]
  have comm {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) : ∀ M ∈ Z, ∀ (c : C M) b, c.1.ψ b (e M) = e (c.1.Q b) := by
    have up {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) (k : ∀ M ∈ Z, ∀ (c : C M) b, c.1.ψ b (e M) ≤ e (c.1.Q b)) M m c b :=
      eq_of_le_of_rk_le (k M m c b) (by simpa using key x 1 (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)
    induction x with
    | const X => exact fun _ _ c b => c.1.const b X
    | var t _ => exact fun _ _ c b => c.1.Y b _ t
    | inf x x' a a' => exact up (x.inf x') fun M m c b => ((c.1.ψ b).inf_le _ _).trans (inf_le_inf (a M m c b).le (a' M m c b).le)
    | comap f x a => exact up (x.comap f) fun M m c b => ((c.1.ψ b).comap_le _ f).trans (Lin.Sub.comap_mono f (a M m c b).le)
    | copy g _ a => exact fun M m c b => by simp [c.1.map_perm, a M m]
    | map f x a =>
      have k M m c b := (Lin.Sub.map_mono f (a M m c b).ge).trans (Lax.map_le _ _ f)
      exact fun M m c b => (eq_of_le_of_rk_le (k M m c b) (by simpa using key (x.map f) (-1) (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)).symm
  refine ⟨M₀, (l m₀).1, (l m₀).2, le, fun c o ι _ e x => ?_⟩
  rw [comm x _ m₀ ⟨c, o⟩, min (fun M => rk (e M)) ⟨x.continuous, ?_⟩ _ (mem m₀ ⟨c, o⟩ true) _ m₀]
  rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
  simp [← c.1.rk_eq (e M), comm x M m, c.1.w_false]

theorem exists_point {Z : Set (Model P L)} (face : IsFace Model.cut Z) (mod : ∀ M ∈ Z, M.IsModule) (m : M ∈ Z) (h : Over e M) {f : Model P L → ℝ}
    (r : Rising f) : ∃ M' ∈ Z, Over e M' ∧ f M ≤ f M' ∧ M'.IsPoint := by
  obtain ⟨M, m, h, le, stable⟩ := exists_stable face m h r
  obtain ⟨V, -, v⟩ := exists_part h
  obtain ⟨U, u⟩ := V.exists_le M.expressions (fun g _ ⟨_, x, e⟩ => ⟨_, x.copy g, by rw [e]⟩) fun X => ⟨_, .const (e X), rfl⟩
  have y t : U.has (M.Y (some 1) t) := u.2 ⟨v t, _, .var t rfl, rfl⟩
  have free {ι κ : Type} [Finite ι] [Finite κ] {a : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ a) {X : M.N.Sub κ} (has : U.has X) (i : Indep (a M) X) :
      rk ((a M).tens X) = rk (a M) * rk X := by
    by_cases hb : X = ⊥; · simp [hb]
    by_cases ht : X = ⊤; · simp [ht, mul_comm]
    obtain ⟨b, x', rfl⟩ := (u.1 has).2
    obtain ⟨c, q, -, o⟩ := exists_cut e rK rL (mod M m) ((mod M m).submodule x') hb ht
    rw [q i, stable c (o U y has) x]
  refine ⟨M, m, h, le, fun ι κ _ _ a a' x x' i => ?_⟩
  by_cases hb : a' M = ⊥; · simp [hb]
  by_cases ht : a' M = ⊤; · simp [ht, mul_comm]
  obtain ⟨c, q, half, -⟩ := exists_cut e rK rL (mod M m) ((mod M m).submodule x') hb ht
  rw [q (i M), stable c (fun b => ?_) x]
  have r {ι : Type} [Finite ι] (A : U.F.Sub ι) : rk (c.ψ b (U.σ A)) = rk A := by
    obtain ⟨R, r, o⟩ := exists_on (a' M)
    obtain ⟨g, off⟩ := exists_on_compl r (U.σ A)
    have i := On.indep_compl o off
    have k := q i.symm
    rw [← tens_comm, rk_reindex, free x'.univ (U.has_perm g ⟨A, rfl⟩) i, mul_comm, mul_left_inj' (by simpa), c.map_perm] at k
    have s := c.rk_eq (U.σ A)
    simp only [Emb.rk_eq, Fintype.sum_bool] at k s
    cases b
    exacts [mul_left_cancel₀ (c.pos false).ne' (by linear_combination s + c.w true * k - rk A * c.w_false), k.symm]
  obtain ⟨σ, s⟩ := exists_emb_of_sup (fun A => c.ψ b (U.σ A)) r (fun l => (c.ψ b).le_comap (U.σ.le_comap l)) fun A B => by
    refine (half b (U.σ A) (U.σ B)).elim (fun k => (eq_of_le_of_rk_le (by simpa using (c.ψ b).sup_le (U.σ A) (U.σ B)) ?_).symm) (by simp)
    rw [← Hom.map_inf] at k
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (c.ψ b (U.σ A)) (c.ψ b (U.σ B)), r A, r B, r (A ⊔ B), k ▸ r (A ⊓ B)]
  exact Part.flat_steps ⟨U.F, U.k, ⟨σ, by simp [s, c.map_perm]⟩, U.flat, by simp [s, U.comm, c.const]⟩ fun t => (y t).imp fun A k => by simp [s, k, c.Y]

end Maass.Remote.DeFinettiTheory
