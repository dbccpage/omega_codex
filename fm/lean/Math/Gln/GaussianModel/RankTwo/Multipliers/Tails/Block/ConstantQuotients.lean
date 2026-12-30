import Gln.GaussianModel.RankTwo.Multipliers.Tails.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.ExactCut
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointTerm

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Cut Lin.Sub Filter Equiv

variable {K : Ground} {p : Probe K} {μ η η' : ℝ} {Z G H Z' G' H' : Sys (Fun K.k)} {S U : Set Site} {N A W D E R N' A' W' C : (Fun K.k).Sub Unit}

variable (p) in
abbrev RigidAt := Rigid K.S.V.const p.sites p.part p.value

variable (p μ η) in
structure Witness (N A W D E R : (Fun K.k).Sub Unit) : Prop where
  quot : W ⊓ D ≤ E
  const : K.S.V.const R
  le : R ≤ N ⊓ W
  spans : exc (N ⊓ (W ⊓ D)) (A ⊔ R) ≤ η * (exc N A * rk W)
  dies : exc (p.part ⊓ R) (p.value N A ⊔ E) ≤ η * μ * (exc N A * rk W)

theorem Witness.copy (h : Witness p μ η N A W D E R) (g : Perm Site) {q : Probe K} (e : q.part = perm g p.part)
    (v : q.value (perm g N) (perm g A) = perm g (p.value N A)) : Witness q μ η (perm g N) (perm g A) (perm g W) (perm g D) (perm g E) (perm g R) := by
  obtain ⟨_, c, _, _, _⟩ := h
  refine ⟨?_, K.S.V.const.perm_mem g c, ?_, ?_, ?_⟩ <;> simpa only [e, v, ← Hom.map_inf, ← Hom.map_sup, Emb.le_iff, Emb.excess_hom_eq, Emb.rk_eq]

theorem Witness.rigid (h : Witness p μ η N A W D E R) (T : Set Site) (o : On p.sitesᶜ R ∧ Disjoint p.sites T ∧ On T N ∧ On T A ∧
    On (p.sites ∪ T)ᶜ W ∧ On (p.sites ∪ T)ᶜ D ∧ On (p.sites ∪ T)ᶜ E := by and_intros <;> sites) : RigidAt p μ η (sys N A) (sys W D) (sys W E) :=
  ⟨T, N, A, W, D, E, R, ⟨rfl, rfl, rfl⟩, o, ⟨h.quot, h.const, h.le⟩, by simpa using h.spans, by simpa using h.dies⟩

namespace RigidAt

theorem of_copy {g} (h : RigidAt (p.copy g) μ η Z G H) (z : K.S.V.const Z.source) : RigidAt p μ η Z G H := by
  obtain ⟨T, N, A, W, D, E, R, ⟨rfl, rfl, rfl⟩, ⟨r, d, n, a, w, o, e⟩, ⟨q, c, l⟩, s, v⟩ := h
  have wit : Witness (p.copy g) μ η N A W D E R := ⟨q, c, l, by simpa using s, by simpa using v⟩
  have value := p.value_copy (A := perm g⁻¹ A) (K.S.V.const.perm_mem g⁻¹ (Sys.source_mem_sys.1 z)) g
  have back : ⇑g⁻¹ '' (p.copy g).sites = p.sites := by simp [Set.image_image]
  have := (wit.copy g⁻¹ (q := p) (by simp) (by simpa using congr(perm g⁻¹ $value.symm))).rigid (⇑g⁻¹ '' T) (by
    rw [← back]; generalize (p.copy g).sites = S at *; and_intros <;> sites)
  simpa only [sys_perm] using this

theorem fresh (h : RigidAt p μ η Z G H) (z : K.S.V.const Z.source) (s : S.Countable) : ∃ (T U : Set Site) (N A W D E R : _), Witness p μ η N A W D E R ∧
    (sys N A = Z ∧ sys W D = G ∧ sys W E = H) ∧ U.Countable ∧ Disjoint (p.sites ∪ S) U ∧ T ⊆ U ∧ On U R ∧ On T N ∧ On T A ∧ On (U \ T) W ∧ On (U \ T) D ∧ On (U \ T) E := by
  obtain ⟨T, N, A, W, D, E, R, ⟨rfl, rfl, rfl⟩, ⟨r, d, n, a, w, o, e⟩, ⟨q, c, l⟩, sp, v⟩ := h
  have wit : Witness p μ η N A W D E R := ⟨q, c, l, by simpa using sp, by simpa using v⟩
  obtain ⟨V, cv, _, _, _, _, _, _⟩ := Site.exists_large (show ∀ᶠ V in Site.large, On V N ∧ On V A ∧ On V W ∧ On V D ∧ On V E ∧ On V R by on_large)
  obtain ⟨g, cp, off⟩ := exists_copies Unit p.countable (cv.mono (Set.sdiff_subset (t := p.sites))) (p.countable.union s) Set.disjoint_sdiff_right
  refine ⟨g () '' (T ∩ V), g () '' (V \ p.sites), _, _, _, _, _, _, wit.copy (g ()) (On.fixed p.on_part (cp.fix ())).symm
    (p.value_perm (Sys.source_mem_sys.1 z) (cp.fix ())), by simp, (cv.mono Set.sdiff_subset).image _, ?_⟩
  replace off := off ()
  clear cp
  and_intros <;> sites

theorem mono (h : RigidAt p μ η Z G H) (m : 0 ≤ μ) (l : η ≤ η') : RigidAt p μ η' Z G H := by
  obtain ⟨T, N, A, W, D, E, R, e, o, c, s, v⟩ := h
  have := mul_nonneg Z.rank_nonneg (H.rank_nonneg.trans H.rank_le_size)
  exact ⟨T, N, A, W, D, E, R, e, o, c, s.trans (by gcongr), v.trans (by gcongr)⟩

theorem const (Q : (Fun K.k).Sub Unit) : RigidAt p μ 0 1 (sys Q ⊥) (sys Q ⊥) := by
  obtain ⟨g, -, o⟩ := Maass.exists_perm_off p.countable (X := (⊤ : (Fun K.k).Sub Unit)) (Class.top _) Q
  rw [← sys_perm g, show perm g (⊥ : (Fun K.k).Sub Unit) = ⊥ by simp]
  exact Witness.rigid (R := ⊥) ⟨by simp, Class.bot _, bot_le, by simp [exc], by simp [exc]⟩ ∅

theorem quot (x : RigidAt p μ η Z G H) (z : K.S.V.const Z.source) (q : IsQuot H' H) : RigidAt p μ η Z G H' := by
  obtain ⟨T, U, N, A, W, D, E, R, h, ⟨rfl, rfl, rfl⟩, u, _, tu, _, _, _, _, _, _⟩ := x.fresh z Set.countable_empty
  obtain ⟨B, l, rfl⟩ := isQuot_sys.1 q
  obtain ⟨g, e, o⟩ := exists_perm_off_family (p.countable.union (u.mono tu)) (X := ![W, E])
    (Fin.forall_fin_two.2 ⟨show On _ W by sites, show On _ E by sites⟩) fun _ : Unit => B
  obtain ⟨w : perm g W = W, e : perm g E = E⟩ := Fin.forall_fin_two.1 e
  replace l : W ⊓ E ≤ perm g B := by rwa [← w, ← e, ← Hom.map_inf, Emb.le_iff]
  replace o := o ()
  have on := p.on_value ‹On T N› ‹On T A›
  rw [← sys_perm g W B, w]
  refine Witness.rigid ⟨(le_inf inf_le_left h.quot).trans l, h.const, h.le, h.spans, (exc_le_exc_of_inf_le_of_le (N := W) ?_ (by have := h.le; order)).trans h.dies⟩ T
  have := Degree.kernel_mul (N := ⊤) (N' := W) (A' := E) (Class.top _) on (by sites) (by sites)
  rw [top_inf_eq] at this
  exact this.trans_le (sup_le_sup (by order) (by order))

theorem half (h : Witness p μ η N A W D E R) (kn : K.S.V.const N) (kn' : K.S.V.const N') (lo : C ≤ N') (hi : A' ⊓ N' ⊔ C = N') (rank : rk C = exc N' A')
    (i : Indep C W') (j : Indep (A' ⊓ N') W') (o : p.sites ⊆ U ∧ On U N ∧ On U A ∧ On U W ∧ On U D ∧ On U E ∧ On U R ∧ On Uᶜ N' ∧ On Uᶜ A' ∧ On Uᶜ W' ∧ On Uᶜ C) :
    exc (N ⊓ (W ⊓ D) ⊓ (N' ⊓ W')) (A ⊔ A' ⊔ R ⊓ (C ⊓ W')) ≤ η * (exc N A * exc N' A' * (rk W * rk W')) ∧
      exc (p.part ⊓ R ⊓ (C ⊓ W')) (p.value (N ⊓ N') (A ⊔ A') ⊔ E) ≤ η * μ * (exc N A * exc N' A' * (rk W * rk W')) := by
  obtain ⟨_, n, a, _, _, _, _, _, _, _, _⟩ := o
  have pos := mul_nonneg (exc_nonneg N' A') (rk_nonneg W')
  have on := p.on_value n a
  have := p.on_part
  constructor
  · have split : R ⊓ (N' ⊓ W') = R ⊓ (A' ⊓ N' ⊓ W') ⊔ R ⊓ (C ⊓ W') := by rw [← Indep.inf_sup (by sites) (by sites), ← j.sup_inf i, hi]
    calc _ ≤ exc (N ⊓ (W ⊓ D) ⊓ (N' ⊓ W')) (A ⊔ R ⊔ A' ⊓ N') := by
          refine exc_le_exc_of_inf_le_of_le (N := ⊤ ⊓ (N' ⊓ W')) ?_ (by order)
          rw [Degree.kernel_mul (S := U) (by sites) (by sites) (by sites) (by sites), top_inf_eq, Indep.sup_inf (by sites) (by sites), split]
          simp only [sup_le_iff]; and_intros <;> order
      _ = exc (N ⊓ (W ⊓ D)) (A ⊔ R) * (exc N' A' * rk W') := by
          rw [Maass.excess_inf_sup_of_on_compl₂ (S := U) (by sites) (by sites) (by sites) (by sites), Cut.excess_inf_of_indep (N := N') (by rw [← hi]; sites) j, inf_comm A', Hulls.excess_inf_right_of_le₂ le_rfl]
      _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_right h.spans pos
  · calc _ ≤ exc (p.part ⊓ R ⊓ (C ⊓ W')) (p.value N A ⊔ E) := by
          refine exc_le_exc_of_inf_le_of_le (N := N') ?_ (by order)
          rw [inf_comm, Indep.sup_inf (by sites) (by sites)]
          exact sup_le_sup (p.value_inf_le kn kn' n a (by sites) _) inf_le_left
      _ = exc (p.part ⊓ R) (p.value N A ⊔ E) * (exc N' A' * rk W') := by rw [Cut.excess_inf_of_indep (by sites) (by sites), i.rk_inf, rank]
      _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_right h.dies pos

theorem exists_ideal (z : (sys N A).Over K.S.V.const K.S.V.field) (s : S.Countable) (n : On Sᶜ N) (a : On Sᶜ A) :
    ∃ C, K.S.V.const C ∧ C ≤ N ∧ A ⊓ N ⊔ C = N ∧ rk C = exc N A ∧ ∃ U : Set Site, U.Countable ∧ Disjoint S U ∧ On U C := by
  obtain ⟨kn, fa, -⟩ := Sys.over_sys.1 z
  obtain ⟨C, c, l, -, e, r⟩ := K.S.V.rich.exists_compl_in (K.S.V.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps fa) kn
  obtain ⟨g, fix, o⟩ := exists_perm_off_family s (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => C
  obtain ⟨f : perm g N = N, f' : perm g A = A⟩ := Fin.forall_fin_two.1 fix
  obtain ⟨U, u, on⟩ := Site.exists_large (eventually_on (perm g C))
  exact ⟨perm g C, by simpa, by rwa [← f, Emb.le_iff], by simpa [f, f'] using congr(perm g $e), by simpa, U \ S, u.mono Set.sdiff_subset, by sites, by sites [o ()]⟩

theorem mul (x : RigidAt p μ η Z G H) (x' : RigidAt p μ η' Z' G' H') (z : Z.Over K.S.V.const K.S.V.field) (z' : Z'.Over K.S.V.const K.S.V.field)
    (g : K.S.V.const G.source) (g' : K.S.V.const G'.source) : RigidAt p μ (η + η') (Z * Z') (G * G') (H * H') := by
  obtain ⟨T, U, N, A, W, D, E, R, h, ⟨rfl, rfl, rfl⟩, u, _, _, _, n, a, w, d, e⟩ := x.fresh z.source Set.countable_empty
  obtain ⟨C, c, lo, hi, r, V, v, _, _⟩ := exists_ideal z (p.countable.union (u.mono (Set.sdiff_subset (t := T)))) (by sites) (by sites)
  obtain ⟨T', U', N', A', W', D', E', R', h', ⟨rfl, rfl, rfl⟩, u', _, _, _, n', a', w', d', e'⟩ := x'.fresh z'.source (u.union v)
  obtain ⟨C', c', lo', hi', r', V', -, _, _⟩ := exists_ideal z' ((p.countable.union (u.union v)).union (u'.mono (Set.sdiff_subset (t := T')))) (by sites) (by sites)
  have kn := (Sys.over_sys.1 z).1
  have kn' := (Sys.over_sys.1 z').1
  rw [Sys.source_mem_sys] at g g'
  have one := half (W' := W') (U := p.sites ∪ U) h kn kn' lo' hi' r' (by sites) (by sites) (by and_intros <;> sites)
  have two := half (W' := W) (U := p.sites ∪ U') h' kn' kn lo hi r (by sites) (by sites) (by and_intros <;> sites)
  have dt : Disjoint T T' := by sites
  have du : Disjoint (U \ T) (U' \ T') := by sites
  have part := p.on_part
  rw [sys_mul_of_disjoint dt n a n' a', sys_mul_of_disjoint du w d w' d', sys_mul_of_disjoint du w e w' e']
  have kernel := Degree.kernel_mul w d (On.compl w' du) (On.compl d' du)
  have rank := Maass.excess_inf_sup_of_on_compl₂ n a (On.compl n' dt) (On.compl a' dt)
  have size := (On.indep w w' du).rk_inf
  have sum {X X' Y Y' P Q : (Fun K.k).Sub Unit} (l : P ≤ X ⊔ X') (y : Y ≤ Q) (y' : Y' ≤ Q) : exc P Q ≤ exc X Y + exc X' Y' := by
    grw [l, excess_sup_le₂]; gcongr
  refine Witness.rigid (R := R ⊓ (C' ⊓ W') ⊔ R' ⊓ (C ⊓ W)) ⟨kernel.trans_le (sup_le_sup (inf_le_of_left_le h.quot) (inf_le_of_right_le h'.quot)),
    Class.sup _ (Class.inf _ h.const (Class.inf _ c' g')) (Class.inf _ h'.const (Class.inf _ c g)), ?_, ?_, ?_⟩ (T ∪ V ∪ (T' ∪ V'))
  · grw [h.le, h'.le, lo, lo']; simp [inf_assoc, inf_comm, inf_left_comm]
  · refine (sum ?_ ?_ ?_).trans ((add_le_add one.1 two.1).trans_eq (by rw [rank, size]; ring))
    · rw [kernel, Indep.inf_sup (by sites) (by sites)]; exact le_of_eq (by ac_rfl)
    · gcongr; exact le_sup_left
    · rw [sup_comm A']; gcongr; exact le_sup_right
  · refine (sum ?_ ?_ ?_).trans ((add_le_add one.2 two.2).trans_eq (by rw [rank, size]; ring))
    · rw [Indep.inf_sup (by sites) (by sites)]; exact le_of_eq (by ac_rfl)
    · gcongr; exact le_sup_left
    · rw [sup_comm A', inf_comm N']; gcongr; exact le_sup_right

theorem pow (h : RigidAt p μ η Z G H) (z : Z.Over K.S.V.const K.S.V.field) (g : K.S.V.const G.source) (m : ℕ) : RigidAt p μ (m * η) (Z ^ m) (G ^ m) (H ^ m) := by
  induction m with
  | zero => simpa using! const ⊤
  | succ m ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using ih.mul h (z.pow m) z (source_pow g m) g

end RigidAt
end RankTwoForms.Tails.Block
