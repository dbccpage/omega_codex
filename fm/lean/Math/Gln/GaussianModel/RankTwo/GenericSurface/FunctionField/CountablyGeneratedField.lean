import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps
import Gln.GaussianModel.Foundations.Moduli.Integers.Fields
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Equiv
open GaussianFoundations.Integers (constants)

theorem exists_universal_perm : ∃ (π : Perm Site) (U : Set Site), U.Countable ∧
    ∀ (g : Perm Site) (V : Set Site), V.Countable → ∃ u : Perm Site, ∀ v ∈ V, u v ∈ U ∧ π (u v) = u (g v) := by
  have (d : ℕ) : Countable (ZMod d) := ZMod.intCast_surjective.countable
  obtain ⟨e, i⟩ := exists_injective_nat (ℕ × Σ d, ZMod d)
  replace i := (Infinite.natEmbedding Site).injective.comp i
  generalize Infinite.natEmbedding Site ∘ e = e at i
  obtain ⟨π, h⟩ := Site.exists_perm (u := e) (v := fun x => e (Equiv.prodCongr (.refl ℕ) (.sigmaCongrRight fun _ => .addRight 1) x))
    (by simp only [i.eq_iff, Equiv.apply_eq_iff_eq, implies_true])
  refine ⟨π, _, Set.countable_range e, fun g V c => ?_⟩
  let Q := Quotient.mk (Perm.SameCycle.setoid g) '' V
  have : Countable Q := c.image _
  obtain ⟨f, j⟩ := exists_injective_nat Q
  have key (r : Site) (a b : ℤ) : (g ^ a) r = (g ^ b) r ↔ (a : ZMod (MulAction.period g r)) = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← MulAction.zpow_smul_eq_iff_period_dvd, sub_eq_neg_add, zpow_add, zpow_neg, mul_smul, inv_smul_eq_iff]
    exact eq_comm
  obtain ⟨u, k⟩ := Site.exists_perm (u := fun x : Q × ℤ => (g ^ x.2) x.1.1.out) (v := fun x => e (f x.1, ⟨MulAction.period g x.1.1.out, x.2⟩)) <| by
    rintro ⟨q, a⟩ ⟨r, b⟩
    obtain rfl | n := eq_or_ne q r
    · simp [i.eq_iff, key]
    refine iff_of_false (fun e => n (Subtype.ext (Quotient.out_equiv_out.1 ?_))) (by simp [i.eq_iff, j.eq_iff, n])
    exact Perm.sameCycle_zpow_left.1 (Perm.sameCycle_zpow_right.1 (e.sameCycle g))
  refine ⟨u, fun v m => ?_⟩
  obtain ⟨n, o⟩ : g.SameCycle (Quotient.mk (Perm.SameCycle.setoid g) v).out v := Quotient.mk_out (s := Perm.SameCycle.setoid g) v
  have a := k (⟨_, v, m, rfl⟩, n)
  have b := k (⟨_, v, m, rfl⟩, 1 + n)
  simp only [zpow_one_add, Perm.mul_apply, o] at a b
  exact ⟨⟨_, a.symm⟩, by simp [a, b, h, add_comm]⟩

section
variable {Ω : Lin} [Sited Ω] {F N : SubField Ω} {ι : Type} [Finite ι]

def IsSeparable (F : SubField Ω) : Prop := ∃ (I : Type) (_ : Countable I) (s : I → Type) (_ : ∀ i, Finite (s i)) (A : ∀ i, Ω.Sub (s i)), F = .gen A

theorem IsSeparable.single (X : Ω.Sub ι) : IsSeparable (.single X) := ⟨Unit, inferInstance, _, inferInstance, fun _ => X, iSup_const.symm⟩

theorem IsSeparable.iSup {J : Type} [Countable J] {F : J → SubField Ω} (h : ∀ j, IsSeparable (F j)) : IsSeparable (⨆ j, F j) := by
  choose I _ s _ A e using h
  exact ⟨Σ j, I j, inferInstance, _, inferInstance, fun i => A i.1 i.2, by simp only [e, SubField.gen, iSup_sigma]⟩

theorem IsSeparable.sup (h : IsSeparable F) (h' : IsSeparable N) : IsSeparable (F ⊔ N) := sup_eq_iSup F N ▸ .iSup (Bool.forall_bool.2 ⟨h', h⟩)

end

variable {L : Lin} [World L] [HasCopies L] {F : SubField L}

theorem exists_exact_swap {I : Type} [Countable I] {s : I → Type} [∀ i, Finite (s i)] (A : ∀ i, L.Sub (s i)) (π : Perm Site) {R U : Set Site} (u : U.Countable)
    (r : R ⊆ U) (f : ∀ s ∈ R, π s = s) :
    ∃ Θ, Neutral Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ j, On U (allCopies A j) → turn Θ (allCopies A j) = perm π (allCopies A j) := by
  classical
  have (i : ℕ × Finset (Perm Site × I)) := (Integers.rich (L := L) le_rfl).exists_swap_family (fun j : i.2 => exchangeable_of_constants_le le_rfl (allCopies A j)) π
    (u.mono r) f (ε := 1 / (i.1 + 1)) (by positivity)
  choose Θ n o p d using this
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (ℕ × Finset (Perm Site × I)))
  have b : Unbounded 𝒰.toFilter := ⟨_, tendsto_fst.mono_left le⟩
  obtain ⟨L', _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun _ => L) fun _ => one_pos
  have : Λ.Diagonal := ⟨b⟩
  obtain ⟨φ, k, -, const⟩ := Λ.exists_ext
  obtain ⟨q, T, fix, t⟩ := Λ.exists_lim_perm (X := Θ) (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩)) (u.union (u.image π))
  have e j (h : On U (allCopies A j)) : turn T (φ (allCopies A j)) = φ (perm π (allCopies A j)) := by
    have : Λ.To (fun i => turn (perm (q i) (Θ i)) (allCopies A j)) (turn T (φ (allCopies A j))) :=
      Λ.to_map _ (Λ.to_inf (.inter fun _ => Λ.to_comap _ t) (Λ.to_comap _ ((const _).left _)))
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto (this.tendsto_dist (const _)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.mono_left le)) ?_)
    filter_upwards [(tendsto_snd.mono_left le).eventually_ge_atTop {j}] with i m
    refine le_trans (le_of_eq ?_) (d i ⟨j, by simpa using m⟩).le
    rw [← (perm (q i)).dist_eq (turn (Θ i) _), map_turn, On.fixed (On.inl h) (fix i), On.fixed (On.inr (On.image h π)) (fix i)]
  have P : IsPacking T := by
    have p i := isPacking_iff_rk.1 ((p i).perm (q i))
    exact isPacking_iff_rk.2 ⟨tendsto_nhds_unique t.tendsto_rk (by simp only [p, tendsto_const_nhds]),
      tendsto_nhds_unique (t.map _).tendsto_rk (by simp only [p, tendsto_const_nhds]), tendsto_nhds_unique (t.map _).tendsto_rk (by simp only [p, tendsto_const_nhds])⟩
  have := φ.neBot_copies k (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, m, h⟩ := ((φ.eventually_dom T).and (eventually_countable_forall.2 fun i => (φ.eventually_dom (φ (A i))).and (φ.eventually_fix (A i)))).exists
  let σ : PartialFieldEmb (⟨c.dom, c.closed, c.dom_perm⟩ : SubField L') L := ⟨c.emb, c.map_perm⟩
  refine ⟨c T, c.neutral m (t.neutral fun i => (constants L).perm_mem _ (n i)), σ.toPPoint.on m (Λ.on_of_to t fun i => on_perm.2 (On.mono (o i) fun s m e => m ?_)), ?_, fun j a => ?_⟩
  · rwa [← (q i).injective (fix i _ (.inl (r e)))]
  · simpa only [isPacking_iff_rk, ← c.emb.map_map _ m, c.emb.rk_eq m, c.emb.rk_eq (c.dom.map m)] using P
  have x : c.dom (φ (allCopies A j)) := by rw [φ.map_perm]; exact c.dom_perm _ (h _).1
  have y : c (φ (allCopies A j)) = allCopies A j := by rw [φ.map_perm, c.map_perm _ (h _).1, (h _).2]
  have := congr(c $(e j a))
  rw [φ.map_perm π, c.map_perm _ x, y] at this
  rw [← this]; unfold turn pack packAlong
  rw [c.emb.map_map, c.emb.map_inf, c.emb.map_comap, c.emb.map_left x, y, c.emb.map_inter]
  · simp only [c.emb.map_comap _ m]
  all_goals intros; in_class

theorem IsSeparable.exists_swaps (h : IsSeparable F) : ∃ Θ : L.Sub (Unit ⊕ Unit), Neutral Θ ∧ (SubField.single Θ).Swaps F := by
  obtain ⟨I, _, s, _, A, rfl⟩ := h
  obtain ⟨π, U, c, all⟩ := exists_universal_perm
  obtain ⟨Θ, n, o, p, e⟩ := exists_exact_swap A π (R := {s ∈ U | π s = s}) c (fun _ => And.left) fun _ => And.right
  refine ⟨Θ, n, Moduli.Subcurve.swaps_of_gen (allCopies A) ?_ fun g R r f α _ j ε pos => ?_⟩
  · have c := (Class.gen (allCopies A)).closed_closure
    have m (p g) := Class.le_closure _ (Class.gen_self (allCopies A) (p, g))
    exact (SubField.gen_le (F := ⟨_, c, fun p _ h => (c.preimage (perm p)).closure_le.2
      (Class.gen_le.2 fun q => by simpa [allCopies, perm_mul] using m (p * q.1) q.2) h⟩)).2 fun g => by simpa [allCopies] using m 1 g
  obtain ⟨V, v, a⟩ := exists_on_family fun a => allCopies A (j a)
  obtain ⟨u, h⟩ := all g _ (v.union r)
  refine ⟨perm u⁻¹ Θ, by simp, on_perm.2 (On.mono o fun s m x => m ?_), p.perm _, fun b => (dist_eq_zero.2 ((perm u).eq_iff.1 ?_)).trans_le pos.le⟩
  · have := h _ (.inr x)
    rw [f _ x] at this
    simpa using this
  have := e (u * (j b).1, (j b).2)
  simp only [allCopies, perm_mul] at this
  rw [map_turn, ← perm_mul, mul_inv_cancel, perm_one, this (On.mono (On.image (a b) u) (Set.image_subset_iff.2 fun s m => (h s (.inl m)).1)), ← perm_mul, ← perm_mul u]
  exact On.congr (a b) fun s m => (h s (.inl m)).2

theorem IsSeparable.exists_separable_rich_field (h : IsSeparable F) (l : F ≤ constants L) : ∃ k, F ≤ k ∧ k ≤ constants L ∧ IsSeparable k ∧ k.Rich := by
  choose Φ p n using fun n : ℕ => World.exists_packing (L := L) (Fin (n + 1))
  choose! Θ t s using fun F : SubField L => IsSeparable.exists_swaps (F := F)
  let k (n : ℕ) : SubField L := n.rec (F ⊔ .gen Φ) fun _ k => k ⊔ .single (Θ k)
  have good (j) : IsSeparable (k j) ∧ k j ≤ constants L := by
    induction j with
    | zero => exact ⟨h.sup (.iSup fun _ => .single _), sup_le l (SubField.gen_le.2 n)⟩
    | succ j h => exact ⟨h.1.sup (.single _), sup_le h.2 (SubField.single_le.2 (t _ h.1))⟩
  refine ⟨⨆ n, k n, le_iSup_of_le 0 le_sup_left, iSup_le fun j => (good j).2, .iSup fun j => (good j).1, fun ι _ _ => ?_, fun g R r f ι _ X x ε pos => ?_⟩
  · obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := ι)).ne'
    exact ⟨_, Moduli.SpecZ.isPacking_comap (p n) (Finite.equivFinOfCardEq e).symm, Class.comap _ (SubField.mem_iSup 0 (SubField.sup_right (SubField.gen_self Φ n)))⟩
  obtain ⟨j, Z, z, d⟩ := (SubField.iSup_directed (monotone_nat_of_le_succ (f := k) fun _ => le_sup_left).directed_le).1 x (ε / 3) (by positivity)
  obtain ⟨T, m, o, p, e⟩ := s _ (good j).1 g R r f z (ε / 3) (by positivity)
  refine ⟨T, SubField.mem_iSup (j + 1) (SubField.sup_right m), o, p, ?_⟩
  linarith [dist_triangle4 (turn T X) (turn T Z) (perm g Z) (perm g X), dist_turn p X Z, (perm g).dist_eq Z X, dist_comm X Z]

end RankTwoForms.Generic
