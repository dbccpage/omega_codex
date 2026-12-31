import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Limits
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.OnePosition

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Maass.Anchored Displacement Lin.Sub Finset Surf

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {S : Surf k} {S' : Surf k'} {f : SitedFieldEmbedding k k'} {T : Set Site}
  {ι J : Type} [Finite ι] [Fintype J] {W : Partition (Fun k) J}

theorem mix_eq_sup {k : Lin} [Tensor k] {W : Partition k J} {G : J → k.Sub Unit} (l : ∀ j, G j ≤ W j) : W.mix G = univ.sup G := by
  simp only [W.mix_unit, inf_of_le_left (l _)]

theorem turn_mix {k : Lin} [Tensor k] {W : Partition k J} {φ : J → Graph k} {G : J → k.Sub Unit} (c : ∀ j, IsChart (φ j)) (o : ∀ j, W.Off (φ j)) (i : ∀ j, Indep (φ j) (G j)) :
    turn (W.mix φ) (W.mix G) = W.mix G := by
  choose u e using fun j => exists_units (c j)
  obtain rfl := funext e
  obtain ⟨Φ, p, m, e⟩ := Anchored.exists_mixture W (fun j => (u j).isUnit) o
  exact e ▸ (Op.turn_eq_iff p).2 (mixture_mem_mix (fun _ => m) (fun _ => o) fun j _ => apply_mem_iff (u j).isUnit (i j).symm)

theorem poles_mix (w : W.In S.V.const.toClass) {Y : J → (Fun k).Sub ι} (y : ∀ j, S.V.Subsheaf (Y j)) :
    S.poles (W.mix Y) = ∑ j, S.poles (Y j ⊓ (W j).pow ι) := by
  have y j := Class.inf _ (y j) (subsheaf_const (Class.pow _ (w j)))
  unfold Partition.mix
  induction (univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons j s n h =>
    rw [sup_cons, sum_cons, ← h]
    refine poles_sup_of_disjoint (W' := (s.sup W).pow ι) (y j) (Class.finsetSup _ fun j _ => y j) (Class.pow _ (w j))
      (Class.pow _ (Class.finsetSup _ fun j _ => w j)) inf_le_right
      (Finset.sup_le fun j m x h => mem_pow.2 fun i => le_sup (f := W) m (mem_pow.1 h.2 i)) (disjoint_iff_inf_le.2 fun x h => ?_)
    have d := W.disjoint_sup (disjoint_singleton_left.2 n)
    rw [sup_singleton] at d
    exact mem_bot.2 (funext fun i => congrFun (mem_bot.1 (d.le_bot ⟨mem_pow.1 h.1 i, mem_pow.1 h.2 i⟩)) ())

theorem poles_cut {Y C : (Fun k).Sub ι} (y : S.V.Subsheaf Y) (c : S.V.const C) : S.poles (Y ⊔ C) + S.poles (Y ⊓ C) ≼ S.poles Y := by
  simpa [poles_const c] using poles_submodular y (subsheaf_const c)

theorem poles_mono {Y C C' : (Fun k).Sub ι} (y : S.V.Subsheaf Y) (c : S.V.const C) (c' : S.V.const C') (l : C ≤ C') : S.poles (C ⊓ Y) ≼ S.poles (C' ⊓ Y) := by
  simpa [poles_const c, ← inf_assoc, l] using poles_inf_le (subsheaf_const c) (Class.inf _ (subsheaf_const c') y)

theorem poles_relation {Γ : Graph (Fun k)} {U₀ U₁ U₂ V₀ V₂ : (Fun k).Sub Unit} (g : S.V.Subsheaf Γ) (u₀ : S.V.const U₀) (u₁ : S.V.const U₁)
    (u₂ : S.V.const U₂) (v₀ : S.V.const V₀) (v₂ : S.V.const V₂) (a : U₀ ≤ U₁) (b : U₁ ≤ U₂) (c : V₀ ≤ V₂) :
    S.poles (V₂ ⊓ Γ.relImage U₁ ⊔ V₀) + (S.poles (U₁ ⊓ Γ.relPreimage V₀ ⊔ U₀) + S.poles (U₀.prod V₀ ⊓ Γ)) ≼ S.poles (U₂.prod V₂ ⊓ Γ) := by
  have m {V : (Fun k).Sub Unit} (v : S.V.const V) := Class.inf _ (subsheaf_const (Class.prod _ u₁ v)) g
  have p : S.V.const (V₀.comap (.snd : Mat (Unit ⊕ Unit) _)) := Class.comap _ v₀
  have q : S.V.const (U₀.comap (.fst : Mat (Unit ⊕ Unit) _)) := Class.comap _ u₀
  refine .trans (.trans (.add ?_ ?_) (poles_cut (m v₂) p)) (poles_mono g (Class.prod _ u₁ v₂) (Class.prod _ u₂ v₂) fun _ h => ⟨b h.1, h.2⟩)
  · convert poles_map_le .snd (Class.sup _ (m v₂) (subsheaf_const p)) using 2
    rw [Lin.Sub.map_sup]; congr 1
    · rw [relImage, inf_comm, ← map_inf_comap, Lin.Sub.prod, inf_right_comm]
    · exact (map_le_iff.2 le_rfl).antisymm' fun x h => ⟨Sum.elim x x, mem_comap.2 (by simpa), by simp⟩
  rw [show U₁.prod V₂ ⊓ Γ ⊓ V₀.comap .snd = U₁.prod V₀ ⊓ Γ by
    rw [inf_right_comm, Lin.Sub.prod, inf_assoc (U₁.comap _), ← comap_inf, inf_of_le_right c]; rfl]
  refine .trans (.add ?_ (.of_eq (congrArg _ ?_))) (poles_cut (m v₀) q)
  · convert poles_map_le .fst (Class.sup _ (m v₀) (subsheaf_const q)) using 2
    rw [Lin.Sub.map_sup]; congr 1
    · rw [relPreimage, inf_comm, ← map_inf_comap, Lin.Sub.prod, inf_comm, inf_assoc]
    · exact (map_le_iff.2 le_rfl).antisymm' fun x h => ⟨Sum.elim x x, mem_comap.2 (by simpa), by simp⟩
  · ext x; exact ⟨fun h => ⟨⟨⟨a h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

theorem const_map (h : S.IsChange S' f) {X : (Fun k).Sub ι} (x : S.V.const X) : S'.V.const (Fun.map f X) := by
  obtain ⟨c, e⟩ := h
  have := c.const x
  rwa [e] at this

variable (S T) in
structure Twist where
  (kernel whole : (Fun k).Sub Unit)
  subsheaf : S.V.Subsheaf kernel
  const : S.V.const whole
  on_kernel : On T kernel
  on_whole : On T whole
  le : kernel ≤ whole
  pos : 0 < exc whole kernel

namespace Twist
variable (t : Twist S T) {A A₀ C N X Y : (Fun k).Sub Unit}

abbrev rank : ℝ := exc t.whole t.kernel

def cls (A : (Fun k).Sub Unit) : S.SystemClass₂ := S.cls (sys A t.kernel)

def twisted (N X : (Fun k).Sub Unit) : S.SystemClass₂ := t.rank⁻¹ • S.poles (N ⊓ (X ⊔ t.kernel))

structure Ideal (A : (Fun k).Sub Unit) : Prop where
  const : S.V.const A
  «on» : On T A
  sup : A ⊔ t.kernel = t.whole

@[simps] def map (h : S.IsChange S' f) : Twist S' T := ⟨Fun.map f t.kernel, Fun.map f t.whole, h.subsheaf t.subsheaf, const_map h t.const,
  SitedFieldEmbedding.on _ t.on_kernel, SitedFieldEmbedding.on _ t.on_whole, Lax.mono _ t.le, by simpa using t.pos⟩

@[simp] theorem rank_map (h : S.IsChange S' f) : (t.map h).rank = t.rank := by simp [rank]

theorem ideal_whole : t.Ideal t.whole := ⟨t.const, t.on_whole, sup_of_le_left t.le⟩

theorem nef_twisted (N X) : Nef (t.twisted N X) := (nef_poles _).smul (inv_pos.2 t.pos).le

theorem twisted_mono (x : S.V.Subsheaf X) (c : S.V.const C) (n : S.V.const N) (l : C ≤ N) : t.twisted C X ≼ t.twisted N X :=
  (poles_mono (Class.sup _ x t.subsheaf) c n l).smul (inv_pos.2 t.pos).le

namespace Ideal
variable {t} (a : t.Ideal A)
include a

theorem map (h : S.IsChange S' f) : (t.map h).Ideal (Fun.map f A) := ⟨const_map h a.const, SitedFieldEmbedding.on _ a.on, by simp [← a.sup]⟩
theorem le : A ≤ t.whole := a.sup ▸ le_sup_left
theorem excess_kernel_eq_rank : exc A t.kernel = t.rank := by simp [rank, exc, a.sup, t.le]
theorem poles_eq : S.poles (A ⊓ t.kernel) = t.rank • t.cls A := by rw [poles_kernel a.const t.subsheaf.1, a.excess_kernel_eq_rank]; rfl

theorem fixed : S.Fixed (sys A t.kernel) := fixed_sys.2 ⟨a.const, t.subsheaf.1, a.excess_kernel_eq_rank ▸ t.pos, Class.inf _ (subsheaf_const a.const) t.subsheaf⟩

theorem cls_map (h : S.IsChange S' f) : (t.map h).cls (Fun.map f A) = h.cl (t.cls A) := smul_right_injective _ t.pos.ne' <| by
  have := (a.map h).poles_eq
  rw [map_kernel, ← Hom.map_inf, ← h.cl_poles (fixed_sys.1 a.fixed).2.2.2, a.poles_eq, rank_map, map_smul] at this
  exact this.symm

theorem inf_sup (c : On Tᶜ C) : C ⊓ A ⊔ t.kernel = C ⊓ t.whole ⊔ t.kernel := by
  rw [← a.sup, (On.indep_compl a.on c).symm.inf_sup (On.indep_compl t.on_kernel c).symm, sup_assoc, sup_of_le_right (inf_le_right (b := t.kernel))]

theorem generates (c : On Tᶜ C) (x : On Tᶜ X) (l : N ≤ t.whole) : N ⊓ (X ⊔ t.kernel ⊔ C ⊓ A) = N ⊓ (X ⊔ C ⊔ t.kernel) := by
  refine le_antisymm (by gcongr 1; order) (le_inf inf_le_left ((inf_le_inf_right _ l).trans ?_))
  rw [← inf_sup_assoc_of_le _ t.le, (On.indep_compl t.on_whole x).inf_sup (On.indep_compl t.on_whole c), sup_assoc, inf_comm _ C, ← a.inf_sup c]
  order

theorem twisted_eq (c : S.V.const C) (x : S.V.Subsheaf X) (oc : On Tᶜ C) (ox : On Tᶜ X) : t.twisted (C ⊓ A) X = S.poles (C ⊓ X) + exc C X • t.cls A := by
  rw [twisted, inf_comm C, sup_comm X, poles_kernel (Class.inf _ a.const c) (Class.sup _ t.subsheaf.1 x.1), excess_inf_sup_of_on_compl₂ a.on t.on_kernel oc ox, a.excess_kernel_eq_rank,
    mul_smul, inv_smul_smul₀ t.pos.ne', poles_kernel c x.1, ← smul_add, ← sys_mul a.on t.on_kernel oc ox]
  obtain e | p := (exc_nonneg C X).eq_or_lt
  · simp only [← e, zero_smul]
  · rw [cls_mul a.fixed (fixed_sys.2 ⟨c, x.1, p, Class.inf _ (subsheaf_const c) x⟩), add_comm]; rfl

theorem twisted_sup (c : S.V.const C) (n : S.V.const N) (x : S.V.Subsheaf X) (oc : On Tᶜ C) (ox : On Tᶜ X) (l : C ⊓ A ≤ N) (u : N ≤ t.whole) {α : S.SystemClass₂}
    (p : Nef α) : dot α (t.twisted N (X ⊔ C)) + exc C X * dot α (t.cls A) ≤ dot α (t.twisted N X) := by
  have := poles_cut (Class.inf _ (subsheaf_const n) (Class.sup _ x t.subsheaf)) (Class.inf _ c a.const)
  rw [inf_sup_assoc_of_le _ l, a.generates oc ox u, inf_right_comm, inf_of_le_right l] at this
  have := (this.smul (inv_pos.2 t.pos).le).dot p
  rw [smul_add] at this
  change dot α (t.twisted _ _ + t.twisted _ _) ≤ dot α (t.twisted _ _) at this
  simp only [a.twisted_eq c x oc ox, dot_add_right, dot_smul_right] at this
  linarith [p.dot_nonneg (nef_poles (C ⊓ X))]

end Ideal

variable {t} {A G B B' : J → (Fun k).Sub Unit}

theorem mix_le (a : ∀ j, t.Ideal (A j)) : W.mix A ≤ t.whole := W.mix_le_iff'.2 fun j => inf_le_of_left_le (a j).le

theorem mix_sup (a : ∀ j, t.Ideal (A j)) (w : W.In (On Tᶜ)) (g : ∀ j, On Tᶜ (G j)) : W.mix G ⊓ W.mix A ⊔ t.kernel = W.mix G ⊓ t.whole ⊔ t.kernel := by
  refine le_antisymm (by gcongr; exact mix_le a) (sup_le ?_ le_sup_right)
  rw [← W.mix_const (w.off_compl t.on_whole), ← W.mix_inf, ← W.mix_inf, W.mix_unit, W.mix_unit]
  refine Finset.sup_le fun j m => le_trans ?_ (sup_le_sup_right (le_sup m) _)
  rw [inf_right_comm _ (A j), (a j).inf_sup (Class.inf _ (g j) (w j))]
  order

theorem le_twisted (a : ∀ j, t.Ideal (A j)) (g : ∀ j, S.V.const (G j) ∧ On Tᶜ (G j)) (n : S.V.const N) (x : S.V.Subsheaf X) (ox : On Tᶜ X)
    (l : ∀ j, G j ⊓ A j ≤ N) (u : N ≤ t.whole) {α : S.SystemClass₂} (p : Nef α) {s : Finset J} {v : ℝ} (h : ∀ j ∈ s, v ≤ dot α (t.cls (A j))) :
    dot α (t.twisted N (X ⊔ s.sup G)) + (rk (X ⊔ s.sup G) - rk X) * v ≤ dot α (t.twisted N X) := by
  induction s using Finset.cons_induction generalizing X with
  | empty => simp
  | cons j s _ i =>
    rw [forall_mem_cons] at h
    have i := i (Class.sup _ x (subsheaf_const (g j).1)) (Class.sup _ ox (g j).2) h.2
    have b := (a j).twisted_sup (g j).1 n x (g j).2 ox (l j) u p
    have c := mul_le_mul_of_nonneg_left h.1 (exc_nonneg (G j) X)
    rw [exc, sup_comm (G j)] at b c
    rw [sup_cons, ← sup_assoc]
    linarith

theorem twisted_le (h : S.IsChange S' f) (a₀ : t.Ideal A₀) (a : ∀ j, t.Ideal (A j)) (w : W.In (S.V.const.toClass ⊓ On Tᶜ)) {σ}
    (b : Between W (S.V.const.toClass ⊓ On Tᶜ) σ B B' Y) (y : S.V.const Y) (oy : On Tᶜ Y) {φ : J → Graph (Fun k)} (chart : ∀ j, IsChart (φ j))
    (sub : ∀ j, S.V.Subsheaf (φ j)) (oφ : ∀ j, On Tᶜ (φ j)) (off : ∀ j, W.Off (φ j)) (idle : ∀ j, Indep (φ j) (B j) ∧ Indep (φ j) (B' j)) :
    h.cl (t.rank • (t.twisted (W.mix B' ⊓ W.mix A) (turn (W.mix φ) Y) + exc Y (W.mix B) • t.cls A₀)) ≼
      h.cl (∑ j, (rk (B' j) - rk (B j)) • S.poles (A₀.prod (A j) ⊓ (φ j ⊔ .prod ⊥ t.kernel))) := by
  have cw : W.In S.V.const.toClass := fun j => (w j).1
  have ow : W.In (On Tᶜ) := fun j => (w j).2
  have cA := cw.mix fun j => (a j).const
  have cB := cw.mix fun j => (b.low_mem j).1
  have cB' := cw.mix fun j => (b.high_mem j).1
  have oB := ow.mix fun j => (b.low_mem j).2
  have lo : W.mix B ≤ Y := (mix_eq_sup fun j => (b.le j).trans (b.le_event j)).trans_le b.low_le
  have hi : Y ≤ W.mix B' := b.le_high.trans (mix_eq_sup b.le_event).ge
  have sK : S.V.Subsheaf (Lin.Sub.prod (⊥ : (Fun k).Sub Unit) t.kernel) := Class.prod _ (Class.bot _) t.subsheaf
  have oK : On T (Lin.Sub.prod (⊥ : (Fun k).Sub Unit) t.kernel) := Class.prod _ (Class.bot _) t.on_kernel
  have sZ j := Class.inf _ (subsheaf_const (Class.prod _ a₀.const (a j).const)) (Class.sup _ (sub j) sK)
  have sum {G : J → (Fun k).Sub Unit} (g : ∀ j, S.V.const (G j) ∧ On Tᶜ (G j)) (l : ∀ j, G j ≤ W j) (i : ∀ j, Indep (φ j) (G j)) :
      S.poles ((W.mix G ⊓ A₀).prod (W.mix G ⊓ W.mix A) ⊓ (W.mix φ ⊔ .prod ⊥ t.kernel)) =
        ∑ j, rk (G j) • S.poles (A₀.prod (A j) ⊓ (φ j ⊔ .prod ⊥ t.kernel)) := by
    rw [← W.mix_sup_const off (ow.off_compl oK), ← W.mix_inf_const _ (ow.off_compl a₀.on), ← W.mix_inf, ← W.mix_prod, ← W.mix_inf,
      poles_mix cw fun j => Class.inf _ (subsheaf_const (Class.prod _ (Class.inf _ (g j).1 a₀.const) (Class.inf _ (g j).1 (a j).const))) (Class.sup _ (sub j) sK)]
    refine sum_congr rfl fun j _ => ?_
    rw [← poles_inf_pow (sZ j) (g j).1 ((On.indep_compl (Class.prod _ a₀.on (a j).on) (g j).2).inf_left ((i j).sup_left (On.indep_compl oK (g j).2)))]
    have e (Q : (Fun k).Sub Unit) : Q.pow (Unit ⊕ Unit) = Q.prod Q := by ext; simp [Unique.forall_iff]
    congr 1; ext x
    have : ∀ x ∈ G j, x ∈ W j := l j
    simp only [e, Lin.Sub.mem_inf, mem_prod]; clear * - this; grind only
  choose u e using fun j => exists_units (chart j)
  obtain ⟨Φ, uΦ, mΦ, eΦ⟩ := Anchored.exists_mixture W (fun j => (u j).isUnit) (by simpa only [e])
  simp only [e] at eΦ
  have oΦ : On Tᶜ Φ.graph := eΦ ▸ ow.mix oφ
  have fix {Z : (Fun k).Sub Unit} (z : On T Z) : Op.turnEmb uΦ Z = Z := Anchored.turn_of_indep uΦ (On.indep_compl z oΦ)
  have fixB : Op.turnEmb uΦ (W.mix B) = W.mix B := by rw [Op.turnEmb_apply, eΦ, turn_mix chart off fun j => (idle j).1]
  set Γ := W.mix φ ⊔ .prod ⊥ t.kernel with eΓ
  have sΓ : S.V.Subsheaf Γ := Class.sup _ ((cw.mono fun _ _ _ => subsheaf_const).mix sub) sK
  have rel x y : Γ.Rel x y ↔ y - (fun i => Φ (x i)) ∈ t.kernel := by
    have m z : z ∈ Φ.graph ↔ Φ (z (.inl ())) = z (.inr ()) := mem_iff_rel.trans Op.rel_graph
    simp only [eΓ, ← eΦ, Lin.Sub.Rel, Lin.Sub.mem_sup, m, mem_prod, mem_bot, ← eq_sub_iff_add_eq', exists_eq_right]
    refine ⟨fun ⟨z, p, q, r⟩ => ?_, fun h => ⟨Sum.elim x fun i => Φ (x i), rfl, by simp [funext_iff], h⟩⟩
    convert r using 1; ext ⟨⟩
    simp [← p, show x () = z (.inl ()) from sub_eq_zero.1 (congrFun q ())]
  have im : W.mix B' ⊓ W.mix A ⊓ Γ.relImage (Y ⊓ A₀) ⊔ W.mix B ⊓ W.mix A = W.mix B' ⊓ W.mix A ⊓ (turn (W.mix φ) Y ⊔ t.kernel) := by
    have : Γ.relImage (Y ⊓ A₀) = Op.turnEmb uΦ (Y ⊓ A₀) ⊔ t.kernel := by
      ext; simp only [mem_relImage, rel, Lin.Sub.mem_sup, Op.turnEmb_apply, Op.mem_turn_graph, exists_exists_and_eq_and, ← eq_sub_iff_add_eq', exists_eq_right]
    have g := a₀.generates (N := W.mix B' ⊓ W.mix A) (turn_mem _ oΦ oy) (Class.bot _) (inf_le_of_right_le (mix_le a))
    rw [bot_sup_eq, bot_sup_eq, sup_comm] at g
    rw [this, Hom.map_inf, fix a₀.on, Op.turnEmb_apply, g, ← eΦ]
    exact sup_of_le_left (le_inf (by gcongr 1; exact lo.trans hi) (inf_le_of_left_le (le_sup_of_le_left (fixB.ge.trans (Lax.mono _ lo)))))
  have pre : Y ⊓ A₀ ⊓ Γ.relPreimage (W.mix B ⊓ W.mix A) ⊔ W.mix B ⊓ A₀ = Y ⊓ A₀ ⊓ (W.mix B ⊔ t.kernel) := by
    have : Γ.relPreimage (W.mix B ⊓ W.mix A) = W.mix B ⊓ A₀ ⊔ t.kernel := by
      ext x
      rw [← Op.apply_mem_turn uΦ (X := _ ⊔ _), ← Op.turnEmb_apply uΦ, Hom.map_sup, Hom.map_inf, fixB, fix a₀.on, fix t.on_kernel, a₀.inf_sup oB,
        ← mix_sup a ow fun j => (b.low_mem j).2]
      simp only [mem_relPreimage, rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', exists_eq_right]
      exact exists_congr fun _ => and_congr_right' sub_mem_comm_iff
    have g := a₀.generates (N := Y ⊓ A₀) oB (Class.bot _) (inf_le_of_right_le a₀.le)
    rw [bot_sup_eq, bot_sup_eq, sup_comm] at g
    rw [this, g]
    exact sup_of_le_left (le_inf (inf_le_inf_right _ lo) (inf_le_of_left_le le_sup_left))
  have c₀ := Class.inf _ cB a₀.const; have c₁ := Class.inf _ y a₀.const; have c₂ := Class.inf _ cB' a₀.const
  have d₀ := Class.inf _ cB cA; have d₂ := Class.inf _ cB' cA
  have := poles_relation (h.subsheaf sΓ) (const_map h c₀) (const_map h c₁) (const_map h c₂) (const_map h d₀) (const_map h d₂)
    (Lax.mono _ (inf_le_inf_right _ lo)) (Lax.mono _ (inf_le_inf_right _ hi)) (Lax.mono _ (inf_le_inf_right _ (lo.trans hi)))
  simp only [← Hom.map_relImage, ← Hom.map_relPreimage, ← Lax.map_prod, ← Hom.map_inf, ← Hom.map_sup, im, pre] at this
  have s {ι : Type} [Finite ι] {C Y : (Fun k).Sub ι} (c : S.V.const C) (y : S.V.Subsheaf Y) := h.cl_poles (Class.inf _ (subsheaf_const c) y)
  have p := a₀.twisted_eq y (subsheaf_const cB) oy oB
  rw [twisted, inv_smul_eq_iff₀ t.pos.ne', poles_const (Class.inf _ y cB), zero_add] at p
  rw [← s d₂ (Class.sup _ (turn_mem _ ((cw.mono fun _ _ _ => subsheaf_const).mix sub) (subsheaf_const y)) t.subsheaf),
    ← s c₁ (Class.sup _ (subsheaf_const cB) t.subsheaf), ← s (Class.prod _ c₀ d₀) sΓ, ← s (Class.prod _ c₂ d₂) sΓ, p,
    sum b.low_mem (fun j => (b.le j).trans (b.le_event j)) fun j => (idle j).1, sum b.high_mem b.le_event fun j => (idle j).2] at this
  refine this.congr ?_
  simp only [twisted, smul_add, smul_inv_smul₀ t.pos.ne', sub_smul, sum_sub_distrib, map_add, map_sub]
  abel

end Twist
end RankTwoForms.Algebraicity₂.Narrow
