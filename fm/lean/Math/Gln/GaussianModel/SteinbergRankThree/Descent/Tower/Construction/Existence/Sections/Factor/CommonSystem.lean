import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.Basic
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Descent
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.VanishingDescent
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.Basic

noncomputable section
namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata SubsystemClass Varieties Lin.Sub
variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {ε : ℝ} {X P W : ℕ → Sys (Fun K.k)} {T : MovingFatPoint O B u}

theorem null_const (o : ∀ᶠ n in 𝒩, (W n).Over K.S.V.const K.S.V.const) : Null u W := by
  rw [← funext fun n => (W n).sys_source]
  refine ((rational_iff_moves (𝓕 := fam K u) (a := 0) (o.mono fun n o => by simpa using! o.mono le_rfl K.S.V.le : (fam K u).Over fun n => sys (W n).source (W n).kernel)).2
    fun i ε e => o.mono fun n o => ?_).elim fun r h => ⟨r, fun i => (h i).antisymm (deg_nonneg ..)⟩
  have := (fam K u).unit_pos n
  have := o.pos
  have c : Neutral ((((fam K u).term n).height i).emb _) := (K.S.V.height i).neutral (Class.inf _ o.source o.kernel)
  exact ⟨_, Neutral.bdl c, by rw [dist_self]; positivity, by rw [Neutral.ht_eq c, Pi.zero_apply]; positivity⟩

theorem variation_mul_const (p : K.S.V.family.Over P) (o : ∀ᶠ n in 𝒩, (W n).Over K.S.V.const K.S.V.const) : O.variation B u (P * W) ≤ O.variation B u P := by
  have w := (null_const (u := u) o).1.over
  refine (O.variation_mul_le B u p w).trans (add_le_of_nonpos_right (O.variation_le_of_fibreImageRankLeak_le B w (o.mono fun n o => ⟨_, _, (W n).sys_source, ?_⟩)))
  have c := Class.inf _ o.source o.kernel
  exact (O.fibreImageRankLeak_le_exc_of_const B (u n) (.of_const c o.source (K.S.V.le o.kernel) inf_le_left) c).trans (by simp [excess_eq_zero₂.2 inf_le_right])

theorem exists_disjoint {α : Type} [Fintype α] {β : α → Type} {s : ∀ a, β a → Set Site} {R : Set Site} (r : R.Countable)
    (h : ∀ a (R : Set Site), R.Countable → ∃ b, (s a b).Countable ∧ Disjoint R (s a b)) :
    ∃ b : ∀ a, β a, (∀ a, (s a (b a)).Countable ∧ Disjoint R (s a (b a))) ∧ Pairwise fun i j => Disjoint (s i (b i)) (s j (b j)) := by
  classical
  suffices ∀ t : Finset α, ∃ b : ∀ a, β a, (∀ a, (s a (b a)).Countable ∧ Disjoint R (s a (b a))) ∧ ∀ i ∈ t, ∀ j ≠ i, Disjoint (s j (b j)) (s i (b i)) from
    (this .univ).imp fun _ h => ⟨h.1, fun i j => h.2 j (by simp) i⟩
  refine Finset.induction ⟨_, fun a => (h a R r).choose_spec, by simp⟩ fun a t _ ⟨b, c, d⟩ => ?_
  obtain ⟨x, k, e⟩ := h a _ (r.union (Set.countable_iUnion fun i => (c i).1))
  rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at e
  refine ⟨Function.update b a x, ?_⟩
  simp only [Function.apply_update s, Function.update_apply]
  grind [Disjoint.symm]

variable (L) in
structure Pair (ε : ℝ) where
  (N A Q A' : ℕ → (Fun L.k).Sub Unit)
  probe : ℕ → Set Site
  sites : Set Site
  countable : sites.Countable
  testSites_subset (i) : probe i ⊆ sites
  on_N (i) : On (probe i)ᶜ (N i)
  on_A (i) : On (probe i)ᶜ (A i)
  on_Q (i) : On (probe i) (Q i)
  const_Q (i) : L.S.V.const (Q i)
  survives {L' : Ground} (g : L.Hom L') (Y D E : ℕ → (Fun L'.k).Sub Unit) : letI σ := Fun.map g.emb
    (∀ᶠ i in 𝒩, L'.S.V.const (Y i) ∧ L'.S.V.const (D i) ∧ L'.S.V.const (E i) ∧ On (probe i)ᶜ (Y i) ∧ On sitesᶜ (D i) ∧ On sitesᶜ (E i) ∧
      Y i ≤ σ (N i) ⊓ D i ∧ 0 < exc (D i) (E i)) →
    ∀ᶠ i in 𝒩, |(subsystemClassMk (σ (Q i) ⊓ Y i) (σ (Q i ⊓ N i) ⊓ D i) (σ (A' i) ⊔ E i)).share - (subsystemClassMk (Y i) (σ (N i) ⊓ D i) (σ (A i) ⊔ E i)).share| ≤ ε

def pair (x : T.Serves X) (p : (fam K u).Rational P) (v : O.variation B u P < ε) (f : K.Hom L) {N A M D : ℕ → (Fun K.k).Sub Unit} {S U : ℕ → Set Site}
    (s : ∀ n, sys (N n) (A n) = X n) (s' : ∀ n, sys (M n) (D n) = P n) (c : ∀ n, (S n ∪ U n).Countable)
    (o : ∀ n, Disjoint (T.probe n).sites (S n) ∧ Disjoint ((T.probe n).sites ∪ S n) (U n) ∧ On (S n) (N n) ∧ On (S n) (A n) ∧ On (U n) (M n) ∧ On (U n) (D n)) : Pair L (3 * ε) where
  N n := Fun.map f.emb (N n ⊓ M n)
  A n := Fun.map f.emb (A n ⊔ D n)
  Q n := Fun.map f.emb (T.probe n).part
  A' n := Fun.map f.emb ((T.probe n).value (N n) (A n) ⊔ D n)
  probe n := (T.probe n).sites
  sites := ⋃ n, (T.probe n).sites ∪ (S n ∪ U n)
  countable := Set.countable_iUnion fun n => (T.probe n).countable.union (c n)
  testSites_subset n := Set.subset_iUnion_of_subset n Set.subset_union_left
  on_N n := SitedFieldEmbedding.on _ (by obtain ⟨_, _, _, _, _, _⟩ := o n; sites)
  on_A n := SitedFieldEmbedding.on _ (by obtain ⟨_, _, _, _, _, _⟩ := o n; sites)
  on_Q n := SitedFieldEmbedding.on _ (T.probe n).on_part
  const_Q n := const_map f (T.probe n).part_mem
  survives {L'} g Y C E h := by
    let e := g.comp f
    have w : ∀ᶠ n in 𝒩, (sys (C n) (E n)).Over L'.S.V.const L'.S.V.const := h.mono fun n h => Sys.over_sys.2 (by tauto)
    filter_upwards [h, x.rational.over, ((T.serves_map e x.rational.over).2 x).share_mul ((rational_up e p).mul (null_const w).1)
      ((variation_mul_const (over_up (u := u) e p.over) w).trans_lt ((T.small.variation_map T.top e p.over).trans_lt v))] with n ⟨y, _, _, oy, oc, oe, l, _⟩ ox k
    have ⟨kn, fa, _⟩ := Sys.over_sys.1 (s n ▸ ox)
    obtain ⟨d, d', on, oa, om, od⟩ := o n
    have sub := Set.compl_subset_compl.2 (Set.subset_iUnion (fun n => (T.probe n).sites ∪ (S n ∪ U n)) n)
    replace oc := On.mono oc sub; replace oe := On.mono oe sub; clear sub
    replace om := (Fun.map e.emb).on om; replace od := (Fun.map e.emb).on od
    have eq (X : (Fun K.k).Sub Unit) : Fun.map g.emb (Fun.map f.emb X) = Fun.map e.emb X := by simp [e, Balls.map_comp]
    simp only [eq, Hom.map_inf, Hom.map_sup, inf_assoc, sup_assoc, ← Probe.value_map _ e kn fa] at l k ⊢
    exact k (S n) _ _ _ _ _ ((SitedFieldEmbedding.sysMap_sys ..).symm.trans congr((Fun.map e.emb).sysMap $(s n)))
      (by rw [← sys_mul om od (by sites) (by sites)]; simp [up_apply, ← s']) d (SitedFieldEmbedding.on _ on) (SitedFieldEmbedding.on _ oa)
      (show On ((T.probe n).sites ∪ S n)ᶜ _ by sites) (show On ((T.probe n).sites ∪ S n)ᶜ _ by sites) oy y l

variable (O) in
def Imposes (z : Centre K L) (B : Ball) (v : ℕ → ℕ) (X : ℕ → Sys (Fun K.k)) (c : ℕ → ℝ) : Prop :=
  ∀ (N A : ℕ → (Fun L.k).Sub Unit) (b : ∀ n, O.Copy z B (v n)), (∀ n, sys (N n) (A n) = up z.toHom X n) → (∀ n, On (b n).sitesᶜ (N n) ∧ On (b n).sitesᶜ (A n)) →
    ∃ p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧ Tendsto (fun n => ((b n).within (N n) (A n) ((b n).relations (N n) (A n) (p n))).share) 𝒩 (𝓝 0) ∧
      ∀ᶠ n in 𝒩, colength ((b n).sections (N n) (A n) (p n)) ≤ c n

set_option maxHeartbeats 800000 in
theorem exists_pair {α : Type} [Fintype α] (x : ∀ m : ℕ, T.Line (O.power B.members u ^ m * X)) (p : (fam K u).Rational P) (v : O.variation B u P < ε) {f : K.Hom L}
    {z : α → Centre K L} {l : α → ℕ} {B' : α → Ball} {w : α → ℕ → ℝ} (b : ∀ i, (z i).toHom = f) (pos : ∀ i, 0 < l i) (m : ∀ i, (B' i).members = B.members)
    (h : ∀ i, Imposes O (z i) (B' i) (l i * u ·) (X * P) (w i)) : ∃ (q : Pair L (3 * ε)) (W X' : ℕ → Sys (Fun K.k)), (∀ n, (W n).Over K.S.V.const K.S.V.const) ∧
    (∀ᶠ n in 𝒩, T.jets X n = X' n) ∧ (∀ n, sys (q.N n) (q.A n) = up f (X * (P * W)) n) ∧ (∀ n, sys (q.Q n ⊓ q.N n) (q.A' n) = up f (X' * (P * W)) n) ∧
    ∀ i, ∃ Y : ℕ → _, (∀ n, Y n ≤ q.N n ∧ On (q.probe n)ᶜ (Y n)) ∧ (∀ᶠ n in 𝒩, colength (subsystemClassMk (Y n) (q.N n) (q.A n)) ≤ w i n) ∧
      ∀ B'', O.Small B'' → B''.members = B.members → B.radius + B''.radius ≤ (B' i).radius →
        Vanishing O B'' (l i • u) (z i) 0 Y q.N q.A ∧ Vanishing O B'' (l i • u) (z i) (3 * ε) (fun n => q.Q n ⊓ Y n) (fun n => q.Q n ⊓ q.N n) q.A' := by
  classical
  have x0 : T.Serves X := by simpa only [pow_zero, one_mul] using (x 0).toServes
  choose N A S cs ds on oa s using fun n => (X n).exists_off (T.probe n).countable
  choose M D U cu du om od s' using fun n => (P n).exists_off ((T.probe n).countable.union (cs n))
  choose c dc apart using fun n => exists_disjoint (((T.probe n).countable.union (cs n)).union (cu n)) fun i _ r => O.exists_copy (z i) (B' i) (l i * u n) r
  have onm (n) : On (S n ∪ U n) (Fun.map f.emb (N n ⊓ M n)) := SitedFieldEmbedding.on _ (by sites [on n, om n])
  have oad (n) : On (S n ∪ U n) (Fun.map f.emb (A n ⊔ D n)) := SitedFieldEmbedding.on _ (by sites [oa n, od n])
  let G (s : Finset α) (n) := s.inf fun i => (c n i).trivial
  have og (s n) : On (⋃ i, (c n i).sites) (G s n) := Class.finsetInf _ fun i _ => On.mono (c n i).on_trivial (Set.subset_iUnion (c n · |>.sites) i)
  have dg (n) := Set.disjoint_iUnion_right.2 fun i => (dc n i).2
  have og' {s i} (h : i ∉ s) (n) : On (c n i).sitesᶜ (G s n) := Class.finsetInf _ fun j m => On.compl (c n j).on_trivial (apart n fun e => h (e ▸ m))
  have g0 (s n) : 0 < rk (G s n) := by
    induction s using Finset.induction with
    | empty => simp [G]
    | insert i s h ih => simpa only [G, Finset.inf_insert] using (mul_pos (c n i).rk_pos ih).trans_eq (On.indep_compl (c n i).on_trivial (og' h n)).rk_inf.symm
  have triv (s n) : (sys (G s n) ⊥).Over K.S.V.const K.S.V.const := Sys.over_const (Class.finsetInf _ fun i _ => (c n i).const) (mt rk_eq_zero.2 (g0 s n).ne')
  have split (i n) : G .univ n = (c n i).trivial ⊓ G {i}ᶜ n := by simp only [G, ← Finset.insert_compl_self i, Finset.inf_insert]
  have cg (n) := Set.countable_iUnion fun i => (dc n i).1
  clear_value G
  have sg (n) : sys (M n ⊓ G .univ n) (D n) = P n * sys (G .univ n) ⊥ := by rw [← s', sys_mul (om n) (od n) (by sites [og .univ n, dg n]) (Class.bot _), sup_bot_eq]
  have both (n) : sys (Fun.map f.emb (N n ⊓ M n)) (Fun.map f.emb (A n ⊔ D n)) = up f (X * P) n := by
    rw [← SitedFieldEmbedding.sysMap_sys, ← sys_mul_of_disjoint (by sites [du n]) (on n) (oa n) (om n) (od n), s, s']; rfl
  refine ⟨pair (U := fun n => U n ∪ ⋃ i, (c n i).sites) x0 (p.mul (null_const (.of_forall (triv .univ))).1) ((variation_mul_const p.over (.of_forall (triv _))).trans_lt v) f s sg
    (fun n => (cs n).union ((cu n).union (cg n))) fun n => ⟨ds n, by sites [du n, dg n], on n, oa n, Class.inf _ (On.inl (om n)) (On.inr (og _ n)), On.inl (od n)⟩,
    _, fun n => sys ((T.probe n).part ⊓ N n) ((T.probe n).value (N n) (A n)), triv .univ, x0.rational.over.mono fun n o => ?_, fun n => ?_, fun n => ?_, fun i => ?_⟩
  · rw [MovingFatPoint.jets, ← s, Probe.jets_sys _ (Sys.over_sys.1 (s n ▸ o)).1 (by sites [on n, ds n]) (by sites [oa n, ds n])]
  · simp only [pair, up_apply, Pi.mul_apply]
    rw [← sg, ← s, sys_mul (on n) (oa n) (by sites [om n, du n, og .univ n, dg n]) (by sites [od n, du n]), SitedFieldEmbedding.sysMap_sys]
  · simp only [pair, up_apply, Pi.mul_apply]
    rw [← sg, sys_mul (by sites [on n, (T.probe n).on_part]) (Probe.on_value _ (on n) (oa n)) (by sites [om n, du n, og .univ n, dg n]) (by sites [od n, du n]),
      SitedFieldEmbedding.sysMap_sys, ← Hom.map_inf, ← inf_assoc]
  have off (n) : On (c n i).sitesᶜ _ ∧ On (c n i).sitesᶜ _ := ⟨On.compl (onm n) (by sites [(dc n i).2]), On.compl (oad n) (by sites [(dc n i).2])⟩
  obtain rfl := b i
  obtain ⟨r, r0, null, few⟩ := h i _ _ (c · i) both off
  have o := funext both ▸ over_up (z i).toHom (x0.rational.over.mul p.over)
  let σ := Fun.map (z i).emb
  let J n := (c n i).relations (σ (N n ⊓ M n)) (σ (A n ⊔ D n)) (r n)
  have oj (n) : On (S n ∪ U n ∪ (c n i).sites) (J n) :=
    on_minimiser (r0 n) (Class.inf _ (On.inl (onm n)) (On.inr (σ.on (c n i).on_source))) (Class.sup _ (On.inl (oad n)) (On.inr (σ.on (c n i).on_kernel)))
  have oy (n) : On (S n ∪ U n ∪ (c n i).sites) ((c n i).vanishing (σ (N n ⊓ M n)) (J n)) :=
    Class.inf _ (Class.inf _ (On.inl (onm n)) (On.inr (σ.on (c n i).on_trivial))) (Class.sup _ (Class.inf _ (On.inl (onm n)) (On.inr (c n i).on_hamming)) (oj n))
  have og₂ (n) : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites)ᶜ (σ (G {i}ᶜ n)) :=
    σ.on (Set.compl_union .. ▸ On.inter (On.compl (og _ n) (dg n)) (og' (by simp) n))
  have oy' (n) : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites) _ := On.mono (oy n) (by sites)
  have on' (n) : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites) _ := Class.inf _ (On.mono (onm n) (by sites)) (On.inr (σ.on (c n i).on_trivial))
  have oa' (n) : On ((T.probe n).sites ∪ S n ∪ U n ∪ (c n i).sites) _ := On.mono (oad n) (by sites)
  have rest (n) : (sys (σ (G {i}ᶜ n)) ⊥).Over L.S.V.const L.S.V.field :=
    Sys.over_const (const_map _ (Sys.over_sys.1 (triv _ n)).1) (mt rk_eq_zero.2 (by simpa only [σ.rk_eq] using (g0 _ n).ne'))
  refine ⟨fun n => (c n i).vanishing (σ (N n ⊓ M n)) (J n) ⊓ σ (G {i}ᶜ n), fun n => ⟨?_, ?_⟩, few.mono fun n h => h.trans_eq' ?_, fun B'' small m' le => ⟨?_, ?_⟩⟩ <;>
    dsimp only [pair]
  · exact (inf_le_inf_right _ inf_le_left).trans_eq (by simp only [σ, split i, Hom.map_inf, inf_assoc])
  · exact Class.inf _ (On.compl (oy n) (by sites [ds n, du n, (dc n i).2])) (On.mono (og₂ n) (by sites))
  · rw [Origin₃.Copy.sections, colength_subsystemClassMk, excess_congr_of_inf_eq (inf_kernel _ (off n)), ← colength_subsystemClassMk, ← colength_mul _ ((g0 {i}ᶜ n).trans_eq (σ.rk_eq _).symm),
      ← subsys_inf (oy' n) (on' n) (oa' n) (og₂ n)]
    simp only [σ, split i, Hom.map_inf, inf_assoc]
  · convert (vanishing_copy (c · i) small ⟨(m i).trans m'.symm |>.le, by linarith [B.pos]⟩ (tendsto_thick T.top (pos i)) o off r0 null).inf
      (fun n => ⟨oy' n, on' n, oa' n, og₂ n⟩) rest using 2
    simp only [σ, split i, Hom.map_inf, inf_assoc]
  have := MovingFatPoint.error_descent x0 (x (l i)) p v (pos i) small (m i) m' le (c · i) (S := S) (J := J) s s' (fun n => by
    have := ds n; have := du n; have := (dc n i).2
    exact ⟨ds n, by sites, on n, oa n, by sites [om n], by sites [od n], On.compl (oj n) (by sites)⟩) (o.mono fun n o => (c n i).over_relations o (off n) (r0 n)) null
  convert (Vanishing.mk this.1 this.2).inf (fun n => ⟨Class.inf _ (σ.on (by sites [(T.probe n).on_part])) (oy' n),
    σ.on (by sites [(T.probe n).on_part, on n, om n, (c n i).on_trivial]), σ.on (by sites [(T.probe n).on_value (on n) (oa n), od n]), og₂ n⟩) rest using 2
  · exact (inf_assoc ..).symm
  · simp only [σ, split i, Hom.map_inf]; ac_rfl

end RankTwoForms.Hybrid.Factor₃
