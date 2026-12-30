import Gln.GaussianModel.Ramanujan.Lattice.WittDigits
import Gln.GaussianModel.Ramanujan.Lattice.Pairs

noncomputable section

namespace RamanujanBound

open Matrix

namespace Lat

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n : ℕ}
  {A B : Lat O K n} {G : Matrix (Fin n) (Fin n) K}

theorem mulVec_mem (h : ∀ j, G.col j ∈ A.sub) (c : Fin n → O) : G *ᵥ (algebraMap O K ∘ c) ∈ A.sub := by
  convert A.sub.sum_mem (t := .univ) fun j _ => A.sub.smul_mem (c j) (h j)
  ext; simp [mulVec, dotProduct, Algebra.smul_def, mul_comm]

theorem col_mem_smul (g : GL (Fin n) K) (j) : g.1.col j ∈ (g • std O K n).sub := by rw [sub_smul_std]; exact Submodule.subset_span ⟨j, rfl⟩

theorem exists_eq_det (h : ∀ j, G.col j ∈ A.sub) :
    ∃ a, algebraMap O K a = (unifUnit O K ^ A.level).1 * G.det ∧ (IsUnit a → ∃ g : GL (Fin n) K, g • std O K n = A ∧ g.1 = G) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  obtain ⟨u, e⟩ := exists_det O g
  obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin n) (Fin n) O, G = g.1 * (algebraMap O K).mapMatrix M := by
    choose M m using fun i j => mem_std.1 (mem_smul.1 (h j)) i
    exact ⟨M, (Units.inv_mul_eq_iff_eq_mul g).1 (Matrix.ext m).symm⟩
  refine ⟨u * M.det, ?_, fun i => ?_⟩
  · rw [det_mul, ← RingHom.map_det, ← GeneralLinearGroup.val_det_apply, ← mul_assoc, ← Units.val_mul, e]; simp
  · obtain ⟨M, rfl⟩ := (isUnit_iff_isUnit_det M).2 (isUnit_of_mul_isUnit_right i)
    exact ⟨g * .map (algebraMap O K) M, by rw [mul_smul, smul_std_eq.2 ⟨M, rfl⟩], rfl⟩

theorem scale_level_le (h : A ≤ B) : B.scale (B.level - A.level) ≤ A := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted B A
  rw [level_smul g (diag ..), level_diag, ← smul_scale]
  simp only [smul_le_smul, ← diag_zero, scale_diag, diag_le_diag] at h ⊢
  exact fun i => by simpa using Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

variable (O) in
theorem exists_mem_sub (x : Fin n → K) : ∃ A : Lat O K n, x ∈ A.sub :=
  have : ((std O K n).sub ⊔ .span O {x}).IsLattice K := .of_le_of_isLattice_of_fg K le_sup_left (Submodule.IsLattice.fg.sup (Submodule.fg_span_singleton x))
  ⟨⟨(std O K n).sub ⊔ .span O {x}⟩, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩

end Lat

namespace Affine

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {A B : Affine k F.p S} {L M : S → F.WLat k n} {l : ℤ}
  {x y : S → Fin n → F.UnramifiedCompletion k} {s₀ : S} {v w : S → F.UnramifiedCompletion k} {T U : Set S}

theorem regVec_const (x : Fin n → F.UnramifiedCompletion k) : A.RegVec fun _ => x := fun _ => reg_const _

theorem RegVec.smul (h : A.RegVec x) {d : S → F.W k} (r : A.Reg fun s => algebraMap _ _ (d s)) : A.RegVec fun s => d s • x s :=
  fun i => (r.mul (h i)).congr fun _ _ => (Algebra.smul_def ..).symm

theorem Reg.closed_eq (h : A.Reg v) (h' : A.Reg w) : A.Closed {s | v s = w s} := by
  obtain ⟨N, a, m, e⟩ := A.regRing.sub_mem h h'
  refine (closed_forall fun i => closed_zeros (m i)).congr fun s m => funext_iff.symm.trans ((Witt.ext_iff (x := a s) (y := 0)).symm.trans ?_)
  simpa [Local.ϖK_ne_zero, sub_eq_zero] using congr($(e s m) = 0)

theorem RegVec.bounded (h : A.RegVec x) : ∀ᶠ M : F.WLat k n in .atTop, ∀ s ∈ A.pts, x s ∈ M.sub := by
  choose N w _ e using h
  choose M m using fun i => Lat.exists_mem_sub (F.W k) (Pi.single i (F.ϖK k ^ N i)⁻¹)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (M i)] with P l s p
  convert P.sub.sum_mem (t := .univ) fun i _ => P.sub.smul_mem (w i s) (l i (m i))
  ext i; simp [Pi.single_apply, Algebra.smul_def, e _ s p, mul_comm, Local.ϖK_ne_zero]

variable (A L) in
def values (s₀ : S) : Submodule (F.W k) (Fin n → F.UnramifiedCompletion k) where
  carrier := {v | ∃ x, A.RegVec x ∧ (∀ s ∈ A.pts, x s ∈ (L s).sub) ∧ x s₀ = v}
  zero_mem' := ⟨_, regVec_const 0, by simp⟩
  add_mem' := fun ⟨x, r, m, e⟩ ⟨y, r', m', e'⟩ => ⟨x + y, fun i => (r i).add (r' i), fun s p => add_mem (m s p) (m' s p), congr($e + $e')⟩
  smul_mem' c _ := fun ⟨_, r, m, e⟩ => ⟨_, r.smul (d := fun _ => c) (reg_const _), fun s p => Submodule.smul_mem _ _ (m s p), congr(c • $e)⟩

variable (A L) in
def Spanned : Prop := ∀ s ∈ A.pts, (L s).sub ≤ A.values L s

theorem RegLat.spanned (h : A.RegLat L) : A.Spanned L := fun s p => by
  obtain ⟨ι, _, v, r, e⟩ := h
  rw [e s p, Submodule.span_le, Set.range_subset_iff]
  exact fun j => ⟨v j, r j, fun s p => e s p ▸ Submodule.subset_span ⟨j, rfl⟩, rfl⟩

theorem spanned_const (L : F.WLat k n) : A.Spanned fun _ => L := fun _ _ x m => ⟨_, regVec_const x, fun _ _ => m, rfl⟩

theorem Spanned.mono (h : A.Spanned L) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : B.Spanned L :=
  fun s m _ v => let ⟨x, a, b, e⟩ := h s (p m) v; ⟨x, fun i => (a i).mono p r, fun s m => b s (p m), e⟩

theorem Spanned.frob (h : A.Spanned L) : A.Spanned fun s => (L s).frob := fun s p => by
  rw [Lat.sub_map, Submodule.span_le, Set.image_subset_iff]
  intro v m
  obtain ⟨x, r, l, rfl⟩ := h s p m
  exact ⟨fun s => F.σK k ∘ x s, fun i => (r i).frob, fun s p => (Lat.comp_mem_map _).2 (l s p), rfl⟩

theorem Spanned.exists_frame (h : A.Spanned L) (lev : ∀ s, (L s).level = l) (p : s₀ ∈ A.pts) :
    ∃ (G : S → Matrix (Fin n) (Fin n) (F.UnramifiedCompletion k)) (d : S → F.W k), (∀ j, A.RegVec fun s => (G s).col j) ∧ (A.Reg fun s => algebraMap _ _ (d s)) ∧
      (fun s => (d s).res) ∈ A.ring ∧ IsUnit (d s₀) ∧ ∀ s ∈ A.pts, (∀ j, (G s).col j ∈ (L s).sub) ∧
        algebraMap _ _ (d s) = (unifUnit (F.W k) _ ^ l).1 * (G s).det ∧ (IsUnit (d s) → ∃ g : GL (Fin n) (F.UnramifiedCompletion k), g • Lat.std .. = L s ∧ g.1 = G s) := by
  obtain ⟨g, e⟩ := MulAction.exists_smul_eq (GL (Fin n) (F.UnramifiedCompletion k)) (Lat.std ..) (L s₀)
  choose x r m v using fun j => h s₀ p (e ▸ Lat.col_mem_smul g j)
  let G s : Matrix (Fin n) (Fin n) (F.UnramifiedCompletion k) := .of fun i j => x j s i
  obtain ⟨d, a, b, c⟩ := ((reg_const (unifUnit (F.W k) _ ^ l).1).mul (reg_det (G := G) fun i j => r j i)).exists_part
  refine ⟨G, d, r, a, b, ?_, fun s p => ⟨fun j => m j s p, ?_⟩⟩
  · obtain ⟨u, h⟩ := Lat.exists_det (F.W k) g
    refine ⟨u, (c s₀ p u ?_).symm⟩
    rw [show G s₀ = g from Matrix.ext fun i j => congrFun (v j) i, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, h, e, lev]; simp
  · obtain ⟨a, h⟩ := Lat.exists_eq_det (G := G s) fun j => m j s p
    rw [lev] at h; rwa [c s p a h.1]

theorem Spanned.exists_retraction (h : A.Spanned L) (lev : ∀ s, (L s).level = l) (p : s₀ ∈ A.pts) :
    ∃ d : S → F.W k, (A.Reg fun s => algebraMap _ _ (d s)) ∧ IsUnit (d s₀) ∧
      ∀ x, A.RegVec x → ∃ y, A.RegVec y ∧ ∀ s ∈ A.pts, y s ∈ (L s).sub ∧ (x s ∈ (L s).sub → y s = d s • x s) := by
  obtain ⟨G, d, g, r, -, u, h⟩ := h.exists_frame lev p
  refine ⟨d, r, u, fun x r => ?_⟩
  choose c a _ e using fun j => ((reg_const (unifUnit (F.W k) _ ^ l).1).mul (reg_det (A := A) (G := fun s => (G s).updateCol j (x s))
    fun i j' => by by_cases e : j' = j <;> simp only [updateCol_apply, e, reduceIte]; exacts [r i, g j' i])).exists_part
  refine ⟨fun s => G s *ᵥ (algebraMap _ _ ∘ (c · s)), fun i => reg_sum (I := .univ) fun j => (g j i).mul (a j), fun s p => ⟨Lat.mulVec_mem (h s p).1 _, fun m => ?_⟩⟩
  rw [← algebraMap_smul (F.UnramifiedCompletion k), (h s p).2.1, mul_smul, ← mulVec_cramer, ← mulVec_smul]
  refine congrArg _ (funext fun j => ?_)
  obtain ⟨a, v, -⟩ := Lat.exists_eq_det (A := L s) (G := (G s).updateCol j (x s)) fun j' => by
    change (fun i => (G s).updateCol j (x s) i j') ∈ _
    by_cases e : j' = j <;> simp only [updateCol_apply, e, reduceIte]; exacts [m, (h s p).1 j']
  rw [lev] at v
  exact (congrArg _ (e j s p a v)).trans v

theorem Spanned.closed_mem (h : A.Spanned L) (lev : ∀ s, (L s).level = l) (r : A.RegVec x) : A.Closed {s | x s ∈ (L s).sub} := fun s p n => by
  obtain ⟨d, a, u, h⟩ := h.exists_retraction lev p
  obtain ⟨y, b, h⟩ := h x r
  obtain ⟨f, m, n, z⟩ := (closed_forall fun i => (b i).closed_eq (r.smul a i)) s p fun e =>
    n ((Submodule.smul_mem_iff_of_isUnit _ u).1 ((funext e : y s = d s • x s) ▸ (h s p).1))
  exact ⟨f, m, n, fun t p m => z t p (congrFun ((h t p).2 m))⟩

theorem Spanned.closed_le (h : A.Spanned L) (h' : A.Spanned M) (lev : ∀ s, (M s).level = l) : A.Closed {s | L s ≤ M s} := fun s p n => by
  obtain ⟨v, m, n⟩ := SetLike.not_le_iff_exists.1 (mt Lat.le_def.2 n)
  obtain ⟨x, r, l, rfl⟩ := h s p m
  obtain ⟨f, m, n, z⟩ := h'.closed_mem lev r s p n
  exact ⟨f, m, n, fun t p m => z t p (m (l t p))⟩

theorem Spanned.bounded (h : A.Spanned L) (lev : ∀ s, (L s).level = l) : ∃ M, ∀ s ∈ A.pts, L s ≤ M := by
  obtain ⟨_, g, ⟨M, h⟩, e⟩ := (A.null_induction (fun g => ∃ M, ∀ s ∈ A.pts, g s ≠ 0 → L s ≤ M) (one_mem _) (by simp)
    (fun f g ⟨M, a⟩ ⟨N, b⟩ => ⟨M ⊔ N, fun s p n => by
      by_cases z : f s = 0
      exacts [le_sup_of_le_right (b s p (by simpa [z] using n)), le_sup_of_le_left (a s p z)]⟩)
    (fun _ _ _ ⟨M, a⟩ => ⟨M, fun s p n => a s p (right_ne_zero_of_mul n)⟩) fun s p _ => by
      obtain ⟨G, d, g, -, r, u, h⟩ := h.exists_frame lev p
      obtain ⟨M, b⟩ := (Filter.eventually_all.2 fun j => (g j).bounded).exists
      refine ⟨_, r, ⟨M, fun s p n => ?_⟩, (u.map _).ne_zero⟩
      obtain ⟨g, e, e'⟩ := (h s p).2.2 (Witt.isUnit_iff.2 n.isUnit)
      rw [← e, Lat.le_def, Lat.sub_smul_std, Submodule.span_le, Set.range_subset_iff, e']
      exact fun j => b j s p).exists
  exact ⟨M, fun s p => h s p (by simp [e s p])⟩

theorem spanned_of_closed {ι : Type} {I : Finset ι} {T : ι → Set S} (c : ∀ i, A.Closed (T i)) (cover : ∀ s ∈ A.pts, ∃ i ∈ I, s ∈ T i)
    (lev : ∀ s, (L s).level = l) (h : ∀ i, (c i).sub.Spanned L) : A.Spanned L := fun s₀ p v m => by
  classical
  obtain ⟨i₀, -, t₀⟩ := cover s₀ p
  suffices ∃ x, A.RegVec x ∧ (∀ s ∈ A.pts, s ∈ (⋃ i ∈ I, T i) ∪ T i₀ → x s ∈ (L s).sub) ∧ x s₀ = v from
    this.imp fun _ h => ⟨h.1, fun s p => h.2.1 s p (.inl (by simpa using cover s p)), h.2.2⟩
  clear cover
  induction I using Finset.induction with
  | empty =>
    obtain ⟨x, r, a, rfl⟩ := h i₀ s₀ ⟨p, t₀⟩ m
    choose y b e using fun j => (r j).lift
    refine ⟨fun s j => y j s, b, fun s p u => ?_, funext fun j => e j s₀ p t₀⟩
    have t : s ∈ T i₀ := by simpa using u
    simpa only [e _ s p t] using a s ⟨p, t⟩
  | insert i I _ ih =>
    obtain ⟨x, r, a, rfl⟩ := ih
    obtain ⟨d, y, q, u, b, e⟩ : ∃ (d : S → F.W k) (y : _), (A.Reg fun s => algebraMap _ _ (d s)) ∧ IsUnit (d s₀) ∧ A.RegVec y ∧
        ∀ s ∈ A.pts, s ∈ T i → y s ∈ (L s).sub ∧ (x s ∈ (L s).sub → y s = d s • x s) := by
      by_cases t : s₀ ∈ T i
      · obtain ⟨d, q, u, h⟩ := (h i).exists_retraction lev ⟨p, t⟩
        obtain ⟨⟨y, b, e⟩, _, q, w⟩ := And.intro (h x fun j => (r j).mono Set.inter_subset_left (c i).le_sub) q.lift
        obtain ⟨d', q, -, w'⟩ := q.exists_part
        choose y' b v using fun j => (b j).lift
        replace w (s p t) := w' s p _ (w s p t).symm
        exact ⟨d', fun s j => y' j s, q, w s₀ p t ▸ u, b, fun s p t => by simpa only [v _ s p t, w s p t] using e s ⟨p, t⟩⟩
      · obtain ⟨f, m, n, z⟩ := c i s₀ p t
        exact ⟨_, _, reg_teich m, n.isUnit.map _, regVec_const 0, fun s p t => by simp [z s p t]⟩
    choose w g o using fun j => (b j).glue (c i) ((closed_biUnion (I := I) fun i _ => c i).union (c i₀)) (r.smul q j)
      fun s p t u => congrFun ((e s p t).2 (a s p u)) j
    refine ⟨_, RegVec.smul (x := fun s j => w j s) g (d := fun _ => u.unit⁻¹.1) (reg_const _), fun s p t => Submodule.smul_mem _ _ ?_, ?_⟩
    · rw [Finset.set_biUnion_insert, Set.union_assoc] at t
      rcases t with t | t
      · rw [funext fun j => (o j s p).1 t]; exact (e s p t).1
      · rw [funext fun j => (o j s p).2 t]; exact Submodule.smul_mem _ _ (a s p t)
    · rw [show (w · s₀) = d s₀ • x s₀ from funext fun j => (o j s₀ p).2 (.inr t₀), smul_smul, u.val_inv_mul, one_smul]

variable {z : S → Pair F k n} {m : S → Marked F k n}

variable (A) in
structure Pairs (z : S → Pair F k n) : Prop where
  lower : A.Spanned fun s => (z s).lower
  upper : A.Spanned fun s => (z s).upper

theorem Pairs.mono (h : A.Pairs z) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : B.Pairs z := ⟨h.1.mono p r, h.2.mono p r⟩

theorem Pairs.closed (h : A.Pairs z) (P Q : Lat F.O F.K n) : A.Closed {s | (z s).Between P Q} :=
  ((spanned_const _).closed_le h.1 fun s => (z s).level_lower).inter (h.2.closed_le (spanned_const _) fun _ => rfl)

theorem Pairs.closed_eq {w : S → Pair F k n} (h : A.Pairs z) (h' : A.Pairs w) : A.Closed {s | z s = w s} :=
  ((h.1.closed_le h'.1 fun s => (w s).level_lower).inter (h.2.closed_le h'.2 fun s => (w s).level_upper)).congr fun _ _ =>
    ⟨fun ⟨a, b⟩ => Pair.ext (Lat.eq_of_level_le a (by simp)) (Lat.eq_of_level_le b (by simp)), fun e => ⟨congr(($e).lower).le, congr(($e).upper).le⟩⟩

theorem Pairs.finite (h : A.Pairs z) : ∃ I : Finset (Lat F.O F.K n), ∀ s ∈ A.pts, ∀ Q, (z s).LiesOnComponent₂ Q → Q ∈ I := by
  obtain ⟨M, a⟩ := h.1.bounded fun s => (z s).level_lower
  obtain ⟨P, b⟩ := (M.scale (-1)).exists_le_extend
  refine ⟨Finset.Icc (P.scale (P.level - 1)) P, fun s p Q o => ?_⟩
  have l : Q ≤ P := (Lat.map_le_map _).1 ((Lat.scale_le_iff.1 (by simpa using o.1.trans (a s p))).trans b)
  exact Finset.mem_Icc.2 ⟨(Lat.scale_anti (sub_le_sub_left o.le_level _)).trans (Lat.scale_level_le l), l⟩

theorem _root_.RamanujanBound.Lat.exists_sub_smul {L M : F.WLat k n} {x y} (l : L ≤ M) (e : M.level = L.level + 1) (m : x ∈ M.sub) (h : x ∉ L.sub)
    (m' : y ∈ M.sub) : ∃ u : F.W k, y - u • x ∈ L.sub := by
  have : (L.sub ⊔ .span _ {x}).IsLattice (F.UnramifiedCompletion k) :=
    .of_le_of_isLattice_of_fg _ le_sup_left (Submodule.IsLattice.fg.sup (Submodule.fg_span_singleton x))
  have c := Lat.sup_eq_of_level (B := ⟨L.sub ⊔ .span _ {x}⟩) l (Lat.le_def.2 (sup_le l (by simpa))) e.le (by simpa [Lat.le_def])
  rw [← c, Lat.sub_sup, sup_left_idem] at m'
  obtain ⟨a, l, _, b, rfl⟩ := Submodule.mem_sup.1 m'
  exact (Submodule.mem_span_singleton.1 b).imp fun u e => by simpa [e]

theorem Family.pairs (h : A.Family m) : A.Pairs fun s => (m s).pair := ⟨h.lower.spanned, fun s p v a => by
  obtain ⟨u, l⟩ := Lat.exists_sub_smul (m s).pair.le (by simp) (m s).marks.1 (m s).marks.3 a
  obtain ⟨x, r, l, e⟩ := h.lower.spanned s p l
  rw [← sub_add_cancel v (u • (m s).x)]
  exact add_mem ⟨x, r, fun s p => (m s).pair.le (l s p), e⟩ (Submodule.smul_mem _ _ ⟨_, h.x, fun s _ => (m s).marks.1, rfl⟩)⟩

theorem Pairs.exists_family (h : A.Pairs z) (p : s₀ ∈ A.pts) :
    ∃ (f : S → k) (r : f ∈ A.ring) (m : S → Marked F k n), f s₀ ≠ 0 ∧ (∀ s, (m s).pair = z s) ∧ (A.away r).Family m := by
  classical
  obtain ⟨_, _, w⟩ := (z s₀).exists_marks
  obtain ⟨⟨x, a, b, rfl⟩, y, c, d, rfl⟩ := And.intro (h.2 s₀ p w.1) (h.2 s₀ p w.2)
  obtain ⟨f, r, ne, v⟩ := (h.1.closed_mem (l := 0) (by simp) a).union (h.1.frob.closed_mem (l := 0) (by simp) c) s₀ p (not_or.2 ⟨w.3, w.4⟩)
  obtain ⟨G, e, g, -, r', u, o⟩ := h.1.exists_frame (l := 0) (by simp) p
  have (s : S) : ∃ m : Marked F k n, m.pair = z s ∧ (s ∈ (A.away (mul_mem r r')).pts → x s = m.x ∧ y s = m.y) := by
    by_cases t : s ∈ (A.away (mul_mem r r')).pts
    · have := not_or.1 (mt (v s t.1) (left_ne_zero_of_mul t.2))
      exact ⟨⟨z s, x s, y s, b s t.1, d s t.1, this.1, this.2⟩, by simp⟩
    · exact ⟨(z s).mark, rfl, (absurd · t)⟩
  choose m i j using this
  refine ⟨_, mul_mem r r', m, mul_ne_zero ne (u.map _).ne_zero, i, ⟨_, inferInstance, _, fun j i => (g j i).mono (fun _ => And.left) (le_away _), fun s t => ?_⟩,
    fun i => ((a i).mono (fun _ => And.left) (le_away _)).congr fun s t => congrFun (j s t).1 i,
    fun i => ((c i).mono (fun _ => And.left) (le_away _)).congr fun s t => congrFun (j s t).2 i⟩
  obtain ⟨g, e, e'⟩ := (o s t.1).2.2 (Witt.isUnit_iff.2 (right_ne_zero_of_mul t.2).isUnit)
  simp only [i, ← e, Lat.sub_smul_std, e']

end Affine

end RamanujanBound
