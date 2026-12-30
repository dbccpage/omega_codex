import Gln.GaussianModel.RationalPoints.Isotropic.Chart
import Gln.GaussianModel.RationalPoints.Scalars.Field

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Finset
variable {L : Lin} [World L] {J ι α β : Type} [Finite ι] {S : Set Site} {A : α → Set Site}

theorem mem_inter_sup [Finite β] {f : β → L.Map Unit Unit} {X : β → L.Sub Unit} {K x} (o : ∀ b, (On S).HasMap (f b)) (o' : ∀ b, On S (X b))
    (k : On Sᶜ K) (h : ∀ b, f b x ∈ X b ⊔ K) : x ∈ (inter fun b => (f b).preimage (X b)) ⊔ K := by
  have one b : x ∈ (f b).preimage (X b) ⊔ K := by
    have : Sum.elim x (f b x) ∈ (f b).graph ⊓ (X b).comap .snd ⊔ K.pow _ := by
      rw [inf_sup_pow (On.indep_compl (o b) k) (by indep), ← comap_sup_pow (by indep)]
      exact ⟨le_sup_left (a := (f b).graph) (Lin.Map.mem_graph.2 rfl), by simpa using h b⟩
    obtain ⟨u, ⟨g, m⟩, v, n, e⟩ := Lin.Sub.mem_sup.1 this
    exact Lin.Sub.mem_sup.2 ⟨fun i => u (.inl i), by simpa [Lin.Map.mem_graph.1 g] using m, _, Lin.Sub.mem_pow.1 n (.inl ()), funext fun i => congrFun e (.inl i)⟩
  have p b := (o b).preimage (o' b)
  refine (Finset.inf_induction (p := fun Y => On S Y ∧ x ∈ Y ⊔ K) (by simp) (fun Y y Z z => ⟨(On S).inf y.1 z.1, ?_⟩) fun b _ => ⟨p b, one b⟩).2
  rw [← pow_unit K, inf_sup_pow (On.indep_compl y.1 k) (On.indep_compl z.1 k), pow_unit]; exact ⟨y.2, z.2⟩

theorem finsetInf_sup_le {U V : α → L.Sub Unit} (d : Pairwise fun a b => Disjoint (A a) (A b)) (u : ∀ a, On (A a) (U a)) (v : ∀ a, On (A a) (V a)) (s : Finset α) :
    (s.inf fun a => V a ⊔ U a) ≤ s.inf V ⊔ s.sup U := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have x : On (A a)ᶜ (s.inf V) := (On _).finsetInf fun b m => On.compl (v b) (d (ne_of_mem_of_not_mem m n).symm)
    have y : On (A a)ᶜ (s.sup U) := (On _).finsetSup fun b m => On.compl (u b) (d (ne_of_mem_of_not_mem m n).symm)
    grw [inf_cons, inf_cons, sup_cons, ih]
    generalize s.inf V = X at x; generalize s.sup U = Y at y
    rw [Indep.sup_inf (by indep) (by indep), Indep.inf_sup (by indep) (by indep)]; order

namespace Chart
variable (τ : α → Chart L J) (d : Pairwise fun a b => Disjoint (τ a).sites (τ b).sites) {s : Finset α} (p : ∀ a, (τ a).P)

def op (s : Finset α) : L.Map Unit Unit :=
  s.noncommProd (fun a => (τ a).f (p a)) fun a _ b _ n => Lin.Map.commute_of_indep (On.indep ((τ a).on_f _) ((τ b).on_f _) (d n))

theorem hasMap_op {P : Class L} (h : ∀ a ∈ s, P.HasMap ((τ a).f (p a))) : P.HasMap (op τ d p s) := (P.subring Unit).toSubmonoid.noncommProd_mem _ _ _ h

variable [Fintype α]

theorem preimage_op_le {X : L.Sub ι} (o : ∀ a ∉ s, On (τ a).sitesᶜ X) : (along ι (op τ d p s)).preimage X ≤ (along ι (op τ d p univ)).preimage X := by
  classical
  have i : (Apart X).HasMap (op τ d p sᶜ) := hasMap_op τ d p fun a m => On.indep_compl ((τ a).on_f _) (o a (mem_compl.1 m))
  have : op τ d p univ = op τ d p sᶜ * op τ d p s := by
    rw [← union_compl s, union_comm]; exact noncommProd_union_of_disjoint disjoint_compl_left ..
  intro x m
  simpa [this] using le_preimage_along i (Lin.Map.mem_preimage.1 m)

@[reducible] def pi : Chart L (α → J) where
  P := ∀ a, (τ a).P
  fintype := .ofFinite _
  piece p a := (τ a).piece (p a)
  f p := op τ d p univ
  lo p := univ.sup fun a => (τ a).lo (p a)
  hi p := (univ.sup fun a => (τ a).lo (p a)) ⊔ univ.inf fun a => (τ a).hi (p a)
  aux := ⋃ a, (τ a).aux
  sites := ⋃ a, (τ a).sites
  subset := Set.iUnion_mono fun a => (τ a).subset
  subq p := have b := Bdl.finsetSup (s := .univ) fun a _ => ((τ a).subq (p a)).1
    ⟨b, Bdl.sup b (Bdl.finsetInf fun a _ => ((τ a).subq _).2), le_sup_left⟩
  on_lo _ := (On _).finsetSup fun a _ => On.mono ((τ a).on_lo _) (Set.subset_iUnion_of_subset a le_rfl)
  on_hi _ := (On _).sup ((On _).finsetSup fun a _ => On.mono ((τ a).on_lo _) (Set.subset_iUnion_of_subset a le_rfl))
    ((On _).finsetInf fun a _ => On.mono ((τ a).on_hi _) (Set.subset_iUnion_of_subset a le_rfl))
  on_f p := hasMap_op τ d p fun a _ => On.mono ((τ a).on_f _) (Set.subset_iUnion_of_subset a le_rfl)
  neutral p := hasMap_op τ d p fun a _ => (τ a).neutral _

theorem pull_le_pi (a : α) {X : J → L.Sub ι} (o : ∀ j b, b ≠ a → On (τ b).sitesᶜ (X j)) : (τ a).pull X ≤ (pi τ d).pull fun j => X (j a) :=
  fun x m => mem_inter.2 fun p => Lin.Map.preimage_mono _ (by gcongr; exact le_sup (f := fun a => (τ a).lo (p a)) (mem_univ a)) <|
    preimage_op_le τ d p (s := {a}) (X := X ((τ a).piece (p a)) ⊔ ((τ a).lo (p a)).pow ι)
      (fun b n => (On _).sup (o _ b (by simpa using n)) ((On _).pow (On.compl ((τ a).in_on le_rfl _).2.1 (d (by simpa using n)))))
      (by simpa [op] using mem_inter.1 m (p a))

theorem pi_le_pi [Fintype β] (e : β ↪ α) {X : (β → J) → L.Sub ι} (o : ∀ j, ∀ a ∉ Set.range e, On (τ a).sitesᶜ (X j)) :
    (pi (fun b => τ (e b)) (d.comp_of_injective e.injective)).pull X ≤ (pi τ d).pull fun j => X (j ∘ e) :=
  fun x m => mem_inter.2 fun p => Lin.Map.preimage_mono _ 
    (sup_le_sup_left (by gcongr; exact Finset.sup_le fun b _ => le_sup (f := fun a => (τ a).lo (p a)) (mem_univ _)) _) <|
    preimage_op_le τ d p (s := univ.map e) (X := X (fun b => (τ (e b)).piece (p (e b))) ⊔ (univ.sup fun b => (τ (e b)).lo (p (e b))).pow ι)
      (fun a n => (On _).sup (o _ a (by simpa using n)) ((On _).pow ((On _).finsetSup fun b _ => On.compl ((τ _).in_on le_rfl _).2.1 (d (by aesop)))))
      (by convert mem_inter.1 m fun b => p (e b) using 3; simp [op, noncommProd])

variable {τ} {C K : Class L}

theorem ChartInClasses.pi (h : ∀ a, (τ a).ChartInClasses C K) : (pi τ d).ChartInClasses C K := fun p =>
  have l := K.finsetSup (s := .univ) fun a _ => (h a (p a)).2.1
  ⟨hasMap_op τ d p fun a _ => (h a _).1, l, K.sup l (K.finsetInf fun a _ => (h a _).2.2)⟩

variable [Fintype J] [DecidableEq α] {W : α → Pieces L J} {ε : α → ℝ}

theorem Fits.pi (h : ∀ a, (τ a).Fits K (W a) (ε a)) : (pi τ d).Fits K (.pi W) (∑ a, ε a) := by
  have ol a p := ((τ a).in_on le_rfl p).2.1; have oh a p := ((τ a).in_on le_rfl p).2.2
  have wl a j := On.mono ((h a).on j).1 Set.sdiff_subset; have wh a j := On.mono ((h a).on j).2 Set.sdiff_subset
  have off {a b} {s : Finset α} (n : a ∉ s) (m : b ∈ s) : (τ b).sites ⊆ (τ a).sitesᶜ := (d (ne_of_mem_of_not_mem m n)).subset_compl_right
  have key (p : ∀ a, (τ a).P) (s : Finset α) : let B' := s.sup fun a => (τ a).lo (p a); let B := B' ⊔ s.inf fun a => (τ a).hi (p a)
      IsSubbundlePair B' B ∧ rk B - rk B' = ∏ a ∈ s, (rk ((τ a).hi (p a)) - rk ((τ a).lo (p a))) ∧
        h0 B' B (-∑ a ∈ s, (W a).shift ((τ a).piece (p a))) ≤ (rk B - rk B') * ∑ a ∈ s, ε a := by
    induction s using Finset.cons_induction with
    | empty => simp [isSubbundlePair_bot, h0_top]
    | cons a s n ih =>
      have x : On (τ a).sitesᶜ (s.inf fun a => (τ a).hi (p a)) := (On _).finsetInf fun b m => On.mono (oh b _) (off n m)
      have y : On (τ a).sitesᶜ (s.sup fun a => (τ a).lo (p a)) := (On _).finsetSup fun b m => On.mono (ol b _) (off n m)
      have q := adds_stair ih.1 ((τ a).subq (p a)) (On.indep_compl ((On _).prod (ol a _) (oh a _)) ((On _).prod y ((On _).sup y x))).symm
      have e (U V B' B : L.Sub Unit) : U ⊔ B' ⊔ (U ⊓ B ⊔ V ⊓ B) = U ⊔ B' ⊔ B ⊓ V := by clear * -; order
      rw [pow_unit, pow_unit, Indep.sup_inf (On.indep_compl (oh a _) y).symm (On.indep_compl (oh a _) x).symm, e, sup_comm _ ((τ a).lo _)] at q
      simp only [sup_cons, inf_cons, prod_cons, sum_cons]
      refine ⟨q.isSubbundlePair_tensor, by rw [q.rk_eq, ih.2.1, mul_comm], (q.h0_le_add (∑ a ∈ s, (W a).shift ((τ a).piece (p a))) _).trans ?_⟩
      rw [q.rk_eq, neg_add_rev, add_neg_cancel_left]
      linarith [mul_le_mul_of_nonneg_left ((h a).slopes (p a)) (sub_nonneg.2 (rk_mono ih.1.3)),
        mul_le_mul_of_nonneg_left ih.2.2 (sub_nonneg.2 (rk_mono ((τ a).subq (p a)).3))]
  have sub a : (τ a).sites \ (τ a).aux ⊆ (⋃ a, (τ a).sites) \ ⋃ a, (τ a).aux := fun x m => ⟨Set.mem_iUnion.2 ⟨a, m.1⟩, fun k =>
      (Set.mem_iUnion.1 k).elim fun b k => (d (i := a) (j := b) (by rintro rfl; exact m.2 k)).ne_of_mem m.1 ((τ b).subset k) rfl⟩
  refine ⟨fun j => ?_, fun g => ?_, fun p => (key p univ).2.2, ?_, ?_⟩
  · have x := (On _).finsetInf (s := .univ) fun a _ => On.mono ((h a).on (j a)).2 (sub a)
    exact ⟨(On _).inf x ((On _).finsetSup fun a _ => On.mono ((h a).on _).1 (sub a)), x⟩
  · classical
    rw [← sum_fiberwise _ (Chart.pi τ d).piece]
    refine sum_congr rfl fun j _ => ?_
    have this a : (W a).weight (j a) = ∑ p with (τ a).piece p = j a, (rk ((τ a).hi p) - rk ((τ a).lo p)) := by
      rw [sum_filter]; simpa using ((h a).weight fun i => if i = j a then 1 else 0).symm
    simp only [Pieces.pi, this, prod_univ_sum, sum_mul]
    exact (sum_congr (by ext; simp [funext_iff]) fun p m => congr($((key p univ).2.1) * g $((mem_filter.1 m).2)).symm).symm
  · have (s : Finset α) x (m : ∀ p, op τ d p s x ∈ s.sup fun a => (W a).lo ((τ a).piece (p a)) ⊔ (τ a).lo (p a)) (_ : ∀ a, Nonempty (τ a).P) :
        x ∈ s.sup fun a => (τ a).pull (W a).lo := by
      induction s using Finset.cons_induction generalizing x with
      | empty => exact m Classical.ofNonempty
      | cons a s n ih =>
        have := mem_inter_sup (x := x) (τ a).on_f (fun q => (On _).sup (wl a ((τ a).piece q)) (ol a q))
          ((On _).finsetSup (s := s) fun b m => On.mono ((τ b).pull_mem ((τ b).in_on le_rfl) (wl b)) (off n m)) fun q => ?_
        · simpa [pull] using this
        refine SetLike.le_def.1 (sup_le (le_sup_of_le_right (SetLike.le_def.2 fun y k => ih y (by simpa using k))) le_sup_left) <|
          mem_inter_sup (S := (τ a).sitesᶜ) (f := (op τ d · s)) (K := (W a).lo ((τ a).piece q) ⊔ (τ a).lo q)
            (fun p => hasMap_op τ d p fun b m => On.mono ((τ b).on_f _) (off n m))
            (fun p => (On _).finsetSup (s := s) fun b m => On.mono ((On _).sup (wl b ((τ b).piece (p b))) (ol b (p b))) (off n m))
            (by rw [compl_compl]; in_class) fun p => ?_
        have e b (k : b ∈ s) : Function.update p a q b = p b := Function.update_of_ne (ne_of_mem_of_not_mem k n) ..
        have := m (Function.update p a q)
        rwa [show op τ d (Function.update p a q) (cons a s n) = op τ d p s * (τ a).f q from
          (noncommProd_cons' ..).trans (congrArg₂ _ (noncommProd_congr rfl (fun b k => by rw [e b k]) _) (by simp)),
          sup_cons, Function.update_self, sup_comm, sup_congr rfl fun b k => by rw [e b k]] at this
    by_cases! n : ∀ a, Nonempty (τ a).P
    · refine (rk_mono fun x m => this univ x (fun p => ?_) n).trans 
        ((apply_sup_le_sum (f := rk) GaussianFoundations.rk_bot (rk_sup_le _ _) _).trans (sum_le_sum fun a _ => (h a).ker))
      have := mem_inter.1 m p
      rw [along_unit, pow_unit, Lin.Map.mem_preimage] at this
      exact SetLike.le_def.1 (le_trans (sup_le_sup_right inf_le_right _) sup_sup.ge) this
    · obtain ⟨a, n⟩ := n
      refine ((rk_mono fun x _ => ?_).trans (h a).ker).trans (single_le_sum (fun a _ => (h a).nonneg) (mem_univ a))
      exact mem_inter.2 n.elim
  choose D b t r l k using fun a => (h a).dom
  refine ⟨inter D, Class.inter _ b, (ht_inter_le fun a => (b a).2).trans (sum_le_sum fun a _ => t a),
    ((excess_mono₃ (fun _ _ => by simp) le_rfl).trans (excess_inter_le_sum (fun _ => ⊤) D)).trans (sum_le_sum fun a _ => r a), fun x m => mem_inter.2 fun p => ?_, fun p x m => ?_⟩
  all_goals
    have one {a X} (o : On (τ a).sites X) (m : (τ a).f (p a) x ∈ X) : op τ d p univ x ∈ X := by
      simpa using preimage_op_le τ d p (s := {a}) (fun b n => On.mono o (off n (mem_singleton_self a))) (x := x) (by simpa [op])
  · rw [along_unit, pow_unit, Lin.Map.mem_preimage]
    exact finsetInf_sup_le d (fun a => ol a (p a)) (fun a => wh a _) univ <| mem_finsetInf.2 fun a u =>
      one ((On _).sup (wh a _) (ol a _)) (by simpa using mem_inter.1 (l a (mem_inter.1 m a)) (p a))
  · rw [Lin.Map.mem_preimage]
    have x₁ := finsetInf_sup_le d (fun a => ol a (p a)) (fun a => wh a ((τ a).piece (p a))) univ <| mem_finsetInf.2 fun a u =>
      one ((On _).sup (wh a _) (ol a _)) (by simpa using mem_inter.1 (l a (mem_inter.1 m a)) (p a))
    have x₂ := finsetInf_sup_le d (fun a => wl a ((τ a).piece (p a))) (fun a => oh a (p a)) univ <| mem_finsetInf.2 fun a u =>
      one ((On _).sup (oh a _) (wl a _)) (by simpa [sup_comm] using k a (p a) (mem_inter.1 m a))
    have i {X : α → L.Sub Unit} (o : ∀ a, On ((τ a).sites \ (τ a).aux) (X a)) a : Apart ((Chart.pi τ d).hi p) (X a) :=
      (On.indep_compl ((Chart.pi τ d).on_hi p) (On.mono (o a) fun _ m => (sub a m).2)).symm
    rw [← pow_unit ((Chart.pi τ d).hi p)]
    refine (inf_sup_pow ((Apart _).finsetInf fun a _ => i (fun a => ((h a).on _).2) a) ((Apart _).finsetSup fun a _ => i (fun a => ((h a).on _).1) a)).ge ?_
    rw [pow_unit]
    exact ⟨SetLike.le_def.1 (sup_le_sup_left le_sup_left _) x₁, SetLike.le_def.1 (sup_le (le_sup_of_le_right le_sup_right) le_sup_left) x₂⟩

end Chart
end GaussianFoundations.Points.Isotropic
