import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

noncomputable section

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {K F : Lin} [Tensor K] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {n : ℕ} {P : Set Site} {X Y : F.Sub ι}

theorem rk_pi_inf_pow {α : Type} [Fintype α] (X : α → F.Sub Unit) (B : F.Sub Unit) : rk (.pi X ⊓ B.pow _) = ∑ a, rk (X a ⊓ B) := by
  rw [← rk_pi]; congr 1; ext; simp [forall_and, Unique.forall_iff]

theorem rk_mix_eq_sum {α : Type} [Fintype α] (Q : Partition F α) (X : α → F.Sub ι) : rk (Q.mix X) = ∑ a, rk (X a ⊓ (Q a).pow ι) := by
  unfold Partition.mix
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s m ih =>
    rw [sup_cons, sum_cons, ← ih, ← rk_sup_add_inf, left_eq_add, rk_eq_zero, ← le_bot_iff, ← pow_bot,
      ← (Q.disjoint_sup (disjoint_singleton_left.2 m)).eq_bot, pow_inf]
    exact inf_le_inf (by simp) (Finset.sup_le fun l m => inf_le_of_right_le (by gcongr; exact le_sup m))

theorem rk_sup_inf {B R : F.Sub ι} (d : B ⊓ R = ⊥) (X) : rk ((X ⊔ R) ⊓ B) = rk (X ⊓ (B ⊔ R)) - rk (X ⊓ R) := by
  have := rk_sup_add_inf (X ⊔ R) B
  rw [sup_right_comm, sup_assoc] at this
  linarith [rk_sup_add_inf X R, rk_sup_add_inf B R, rk_sup_add_inf X (B ⊔ R), rk_eq_zero.2 d]

structure Grading (F : Lin) (n : ℕ) where
  (R D : ℕ → F.Sub Unit)
  top : R 0 = ⊤
  bot : R n = ⊥
  sup (k : ℕ) : D k ⊔ R (k + 1) = R k
  inf (k : ℕ) : D k ⊓ R (k + 1) = ⊥

namespace Grading

variable (γ : Grading F n)

@[simps] def map (γ : Grading K n) (e : SitedFieldEmbedding K F) : Grading F n :=
  ⟨fun k => e (γ.R k), fun k => e (γ.D k), by simp [γ.top], by simp [γ.bot], fun k => by rw [← Hom.map_sup, γ.sup],
    fun k => by rw [← Hom.map_inf, γ.inf]; simp⟩

def In (C : Class F) : Prop := ∀ k, C (γ.R k) ∧ C (γ.D k)

theorem antitone : Antitone γ.R := antitone_nat_of_succ_le fun k => le_sup_right.trans (γ.sup k).le

theorem sum_sub (f : F.Sub Unit → ℝ) : ∑ k : Fin n, (f (γ.R k) - f (γ.R (k + 1))) = f ⊤ - f ⊥ := by
  rw [← γ.top, ← γ.bot, ← sum_range_sub' (f <| γ.R ·), sum_range]

@[simps] def partition : Partition F (Fin n) where
  event k := γ.D k
  sup_eq := top_unique <| γ.top ▸ Nat.decreasingInduction (motive := fun k _ => γ.R k ≤ _)
    (fun k l h => γ.sup k ▸ _root_.sup_le (le_sup_of_le (mem_univ ⟨k, l⟩) le_rfl) h) (by simp [γ.bot]) n.zero_le
  sum_rk := by
    have e (k : ℕ) : rk (γ.R k) - rk (γ.R (k + 1)) = rk (γ.D k) := by simpa [γ.sup] using (rk_sup_inf (γ.inf k) ⊤).symm
    simpa [e, rk_bot] using γ.sum_sub rk

def layer (k : ℕ) (X : F.Sub ι) : F.Sub ι := X ⊓ (γ.R k).pow ι ⊔ (γ.R (k + 1)).pow ι

theorem rk_layer_inf {k B} (l : B ≤ γ.D k) (X : F.Sub ι) :
    rk (γ.layer k X ⊓ B.pow ι) = rk (X ⊓ (B ⊔ γ.R (k + 1)).pow ι) - rk (X ⊓ (γ.R (k + 1)).pow ι) := by
  rw [layer, rk_sup_inf (by rw [← pow_inf, eq_bot_mono (inf_le_inf_right _ l) (γ.inf k), pow_bot]), ← pow_sup]
  simp only [inf_assoc, ← pow_inf, inf_eq_right.2 (γ.antitone k.le_succ), inf_eq_right.2 ((sup_le_sup_right l _).trans (γ.sup k).le)]

theorem rk_mix_layer (X : F.Sub ι) : rk (γ.partition.mix (γ.layer · X)) = rk X := by
  simpa [rk_mix_eq_sum, γ.rk_layer_inf le_rfl, γ.sup, rk_bot] using γ.sum_sub fun R => rk (X ⊓ R.pow ι)

def gr : Spec F F where
  toFun X := γ.partition.mix (γ.layer · X)
  rk_eq := γ.rk_mix_layer
  map_top := eq_of_le_of_rk_le le_top (γ.rk_mix_layer _).ge
  map_bot := rk_eq_zero.1 ((γ.rk_mix_layer _).trans rk_bot)
  le_comap {ι κ _ _ f X Y} l := by
    have p (R : F.Sub Unit) : R.pow ι ≤ (R.pow κ).comap f := map_le_iff.1 (by simpa using (map_inf_pow (Q := R) .top_left f).trans_le inf_le_right)
    rw [← Partition.mix_comap]
    exact Partition.mix_mono _ fun k => _root_.sup_le ((inf_le_inf l (p _)).trans (comap_mono (X := Y ⊓ _) f le_sup_left))
      ((p _).trans (comap_mono f le_sup_right))

theorem gr_apply (X : F.Sub ι) : γ.gr X = γ.partition.mix (γ.layer · X) := rfl

variable {γ}

theorem In.map {γ : Grading K n} (h : γ.In (On P)) (e : SitedFieldEmbedding K F) : (γ.map e).In (On P) := fun k => ⟨e.on (h k).1, e.on (h k).2⟩

theorem In.mono {S} (h : γ.In (On P)) (l : P ⊆ S) : γ.In (On S) := fun k => ⟨On.mono (h k).1 l, On.mono (h k).2 l⟩

theorem In.layer {C : Class F} (h : γ.In C) (x : C X) (k) : C (γ.layer k X) := C.sup (C.inf x (C.pow (h _).1)) (C.pow (h _).1)

theorem In.partition {C : Class F} (h : γ.In C) : γ.partition.In C := fun k => (h k).2

theorem In.gr {C : Class F} (h : γ.In C) (x : C X) : C (γ.gr X) := h.partition.mix fun k => h.layer x k

theorem In.exists_countable (h : γ.In (On P)) : ∃ S ⊆ P, S.Countable ∧ γ.In (On S) := by
  obtain ⟨S, l, s, o⟩ := On.exists_countable_family (X := Sum.elim γ.R γ.D) (Sum.rec (h · |>.1) (h · |>.2))
  exact ⟨S, l, s, fun k => ⟨o (.inl k), o (.inr k)⟩⟩

theorem In.gr_off (h : γ.In (On P)) (x : On Pᶜ X) : γ.gr X = X := by
  refine (eq_of_le_of_rk_le ?_ (γ.gr.rk_eq X).le).symm
  conv_lhs => rw [← γ.partition.mix_const (h.partition.off x)]
  refine sup_mono_fun fun k _ => le_inf (le_sup_of_le_left ?_) inf_le_right
  gcongr; exact le_sup_left.trans (γ.sup k).le

theorem map_layer (γ : Grading K n) (e : SitedFieldEmbedding K F) (k) (X : K.Sub ι) : e (γ.layer k X) = (γ.map e).layer k (e X) := by simp [layer]

theorem map_mix (γ : Grading K n) (e : SitedFieldEmbedding K F) (X : Fin n → K.Sub ι) : e (γ.partition.mix X) = (γ.map e).partition.mix fun k => e (X k) :=
  γ.partition.map_mix e.toEmb X

theorem map_gr (γ : Grading K n) (e : SitedFieldEmbedding K F) (X : K.Sub ι) : e (γ.gr X) = (γ.map e).gr (e X) := by simp only [gr_apply, map_mix, map_layer]

end Grading

open Nullstellensatz in
theorem exists_grading [Complete F] [IsRich F] {N L : ℕ} (p : P.Countable) (l : 0 < (L : ℝ)) (Z : Fin N → F.Sub Unit) :
    ∃ γ : Grading F (N * L + 1), γ.In (On Pᶜ) ∧
      ∀ (k : ℕ) B, On Pᶜ B → ∑ m, rk (Z m ⊓ B) - k / L * rk B ≤ ∑ m, rk (Z m ⊓ γ.R k) - k / L * rk (γ.R k) := by
  have s : Nullstellensatz.Supermodular (fun B => ∑ m, rk (Z m ⊓ B)) 0 N := by
    have := Terms.supermodular (F := univ) (w := fun _ => 1) ⟨by simp, fun m _ => Shadow.lawSupportedIn_ind (Z m)⟩
    unfold mix at this; simpa using this
  have lat : Flag.IsLat fun B : F.Sub Unit => On Pᶜ B := ⟨Class.bot _, Class.top _, Class.inf _, Class.sup _⟩
  obtain ⟨E, h⟩ := s.exists_shadow lat (On.closed _ _)
  obtain ⟨top, bot⟩ := Flag.lawSupportedIn_Icc_iff.1 (h.lawSupportedIn_of_supermodular lat s)
  choose C _ o c using fun k : ℕ => rich_top.exists_isCompl_off auxiliaryOperator_top p (h.mem (k / L))
  refine ⟨⟨fun k => E (k / L), fun k => C (k + 1) ⊓ E (k / L), by simpa, bot _ (by simp [lt_div_iff₀ l]), fun k => ?_, fun k => ?_⟩,
    fun k => ⟨h.mem _, Class.inf _ (o _) (h.mem _)⟩, fun k B => h.max _⟩
  · rw [sup_comm, ← sup_inf_assoc_of_le _ (by gcongr; simp), (c _).sup_eq_top, top_inf_eq]
  · rw [inf_right_comm, (c _).symm.inf_eq_bot, bot_inf_eq]

end SteinbergRankThree.Descent.Matrices.Slabs
