import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank.LayerBound
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Sites.Words
noncomputable section
namespace SteinbergRankThree.Generation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {S R : Set Site} {Z K W : Ω.Sub Unit} {c q ε : ℝ} {g : ℕ × ℕ → Equiv.Perm Site}

@[simp] theorem pow_unit (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; simp

def core (g : ℕ × ℕ → Equiv.Perm Site) (q : ℝ) (n : ℕ) (Z : Ω.Sub Unit) : Ω.Sub Unit :=
  (range ⌈n / q ^ n⌉₊).sup fun a => (range n).inf fun b => perm (g (a, b)) Z

theorem core_mem {F : SubField Ω} (z : F Z) (n) : F (core g q n Z) :=
  F.toClass.finsetSup fun _ _ => F.toClass.finsetInf fun _ _ => F.perm_mem _ z

theorem map_core {F : SubField Ω} (σ : PartialFieldEmb F Ω') (z : F Z) (n) : σ (core g q n Z) = core g q n (σ Z) := by
  unfold core
  rw [σ.map_finsetSup fun _ _ => F.toClass.finsetInf fun _ _ => F.perm_mem _ z]
  refine sup_congr rfl fun a _ => ?_
  rw [σ.map_finsetInf fun _ _ => F.perm_mem _ z]
  exact inf_congr rfl fun b _ => σ.map_perm _ z

theorem excess_finsetInf_le_pow {g : ℕ → Equiv.Perm Site} (k : Copies S R g) (z : On (S ∪ R) Z) (o : On S K) (h : ShareLe Rᶜ Z K c) (p : 0 ≤ c)
    (s : Finset ℕ) : exc (s.inf fun b => perm (g b) Z) K ≤ c ^ s.card := by
  induction s using Finset.induction with
  | empty => exact (excess_le_rk₂ ..).trans (by simp)
  | insert a s n ih =>
    have y : On (g a '' R)ᶜ (s.inf fun b => perm (g b) Z) := Class.finsetInf _ fun b m =>
      On.compl (On.copy z (k.fix b)) (Set.disjoint_union_right.2 ⟨(k.shared a).symm, k.pairwise fun e => n (e ▸ m)⟩)
    have := h.le (Q := perm (g a)⁻¹ (s.inf fun b => perm (g b) Z)) (by
      rwa [← on_image_perm (g := g a), perm_perm_inv, Set.image_compl_eq (g a).bijective])
    rw [← (perm (g a)).excess_hom_eq, ← (perm (g a)).excess_hom_eq _ K] at this
    simp only [pow_unit, Hom.map_inf, perm_perm_inv, On.fixed o (k.fix a)] at this
    rw [inf_insert, card_insert_of_notMem n, pow_succ']
    exact this.trans (mul_le_mul_of_nonneg_left ih p)

theorem eventually_excess_core_lt (k : Copies S R g) (p : 0 ≤ c) (l : c < q) (u : q ≤ 1) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Z K : Ω.Sub Unit, On (S ∪ R) Z → On S K → ShareLe Rᶜ Z K c → exc (core g q n Z) K < ε := by
  have r := p.trans_lt l
  have t := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg p r.le) ((div_lt_one r).2 l)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p r.le) ((div_lt_one r).2 l))
  filter_upwards [t.eventually_lt_const (u := ε) (by simpa)] with n b Z K z o h
  have (s : Finset ℕ) : exc (s.sup fun a => (range n).inf fun b => perm (g (a, b)) Z) K ≤ s.card * c ^ n := by
    induction s using Finset.induction with
    | empty => simp [exc]
    | insert a s m ih =>
      have := excess_finsetInf_le_pow (k.comp (Prod.mk_right_injective a)) z o h p (range n)
      rw [card_range] at this
      rw [sup_insert, card_insert_of_notMem m]
      exact (excess_sup_le₂ ..).trans (by push_cast; linarith)
  refine ((this _).trans ?_).trans_lt b
  grw [card_range, (Nat.ceil_lt_add_one (by positivity)).le, add_mul, one_mul]
  exact add_le_add (by rw [div_pow]; exact le_of_eq (by ring)) (pow_le_pow_left₀ p (le_div_self p r u) n)

theorem eventually_excess_core_lt_of_inf_le (k : Copies S R g) (w : On R W) (p : 0 < rk W) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Z K : Ω.Sub Unit, On S K → K ⊓ W ≤ Z → exc K (core g (rk W) n Z) < ε := by
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_lt_const e] with n b Z K o l
  have i {a b} (n : a ≠ b) : Indep (perm (g a) W) (perm (g b) W) := On.indep (On.image w _) (On.image w _) (k.pairwise n)
  have j (a) : On Sᶜ ((range n).inf fun b => perm (g (a, b)) W) := Class.finsetInf _ fun b _ => On.compl (On.image w _) (k.shared _)
  have le : K ⊓ core g (rk W) n W ≤ core g (rk W) n Z := by
    have := inf_pow_finsetSup (s := range ⌈n / rk W ^ n⌉₊) fun a _ => On.indep_compl o (j a)
    simp only [pow_unit] at this
    refine this.le.trans (sup_mono_fun fun a _ => Finset.le_inf fun b m => (inf_le_inf_left _ (Finset.inf_le m)).trans ?_)
    simpa [On.fixed o (k.fix _)] using (perm (g (a, b))).mono l
  have r : rk (core g (rk W) n W) = 1 - (1 - rk W ^ n) ^ ⌈n / rk W ^ n⌉₊ := by
    have (a : ℕ) : rk ((range n).inf fun b => perm (g (a, b)) W) = rk W ^ n := by
      rw [rk_finsetInf_indep (B := fun b => perm (g (a, b)) W) fun b _ c _ n => i (by simpa)]; simp
    rw [core, rk_finsetSup_indep (B := fun a => (range n).inf fun b => perm (g (a, b)) W) fun a _ a' _ n => Indep.of_apart (Class.finsetInf _ fun b _ =>
      (Indep.of_apart (Class.finsetInf _ fun c _ => (i (by simp [n.symm])).apart)).symm.apart)]
    simp only [this, prod_const, card_range]
  refine ((excess_mono₃ le_rfl le).trans ?_).trans_lt b
  rw [excess_of_ge₂ inf_le_left, (On.indep_compl o (Class.finsetSup _ fun a _ => j a) : Indep K (core g (rk W) n W)).rk_inf, r]
  have u : 0 ≤ 1 - rk W ^ n := sub_nonneg.2 (pow_le_one₀ p.le (rk_le_one W))
  calc _ = rk K * (1 - rk W ^ n) ^ ⌈n / rk W ^ n⌉₊ := by ring
    _ ≤ 1 * Real.exp (-rk W ^ n) ^ ⌈n / rk W ^ n⌉₊ := by gcongr; exacts [rk_le_one K, Real.one_sub_le_exp_neg _]
    _ ≤ _ := by
      have := (div_le_iff₀ (pow_pos p n)).1 (Nat.le_ceil (n / rk W ^ n))
      simpa [← Real.exp_nat_mul]

end SteinbergRankThree.Generation
