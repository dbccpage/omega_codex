import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
namespace Maass.Anchored.Smoothing
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {U K : Ω.Sub Unit} {X Y : Ω.Sub ι} (c : Cancel S ⊥ U)

theorem map_sup_eq (f : Mat ι κ) (X : Ω.Sub ι) (Y : Ω.Sub κ) : X.map f ⊔ Y = (X.prod Y).map ((Mat.fst + .snd).comp (f.prod (1 : Mat κ κ))) := by
  rw [← Lin.Sub.map_map, Lin.Sub.sup_eq_map, ← prod_map, Lin.Sub.map_one]

@[simp] theorem down_pow (K : Ω.Sub Unit) : c.down (K.pow ι) = (c.down K).pow ι := by
  ext; simp only [c.mem_down, pow_bot, sup_bot_eq, mem_pow]; exact forall_comm

theorem down_inf (X Y : Ω.Sub ι) : c.down (X ⊓ Y) = c.down X ⊓ c.down Y := c.down_inf (by simp) _

theorem down_sup_pow (y : On (S ∪ c.new)ᶜ Y) (k : On S K) : c.down (Y ⊔ K.pow ι) = Y ⊔ (c.down K).pow ι := by
  have i {K : Ω.Sub Unit} (k : On S K) : Indep Y K := (On.indep_compl (On.inl k) y).symm
  have e := sup_pow_iInf (Y := Y) (R := fun b => cond b K U) (Bool.rec (i c.on_top) (i k))
  simp only [iInf_bool_eq, cond] at e
  rw [← down_pow, ← c.down_inf_source (K.pow ι), sup_comm Y (c.down _), ← pow_inf,
    ← c.down_sup_off (c.off_new (Class.pow _ (Class.inf _ k c.on_top))) y (pow_mono inf_le_right), sup_comm _ Y, e, down_inf, left_eq_inf]
  exact le_top.trans (c.down_source.ge.trans (c.down_mono le_sup_right))

theorem down_mix {α : Type} [Fintype α] {Q : Partition Ω α} (o : Q.In (On (S ∪ c.new)ᶜ)) {X : α → Ω.Sub ι} (x : ∀ a, Q.Off (X a)) :
    (Q.mix fun a => c.down (X a)) = c.down (Q.mix X) := by
  have g : Q.Off (c.along ι).graph := o.off_compl c.in_on.along
  simp only [Cancel.down, pow_bot, sup_bot_eq, Lin.Map.preimage]
  rw [Q.mix_relPreimage (fun _ => g) fun a => Class.left _ (x a), Q.mix_const g, Q.mix_left]

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} (v : C.Var) {s : ℝ}

def Below (X Y : Ω.Sub ι) (s : ℝ) : Prop := ∀ Z, v.Subbundle₃ Z → X ≤ Z → Z ≤ Y → v.ht X - v.ht Z ≤ s * (rk Z - rk X)

variable {v} {L : Lin} [World L] {Q : Type} [MulAction G Q] [Points G Q] (W : v.Small L Q)

theorem exists_small (x : v.Subbundle₃ X) : ∃ A, Bdl A ∧ W.ext.emb A = X := by
  obtain ⟨A, rfl⟩ := W.ext.emb.range_apply.1 (W.range_eq ▸ x.1)
  exact ⟨A, W.bdl_iff.1 x, rfl⟩

theorem below_iff {X Y : L.Sub ι} : Below v (W.ext.emb X) (W.ext.emb Y) s ↔ SlopesLe 0 X Y s := by
  rw [slopesLe_zero]
  refine ⟨fun h Z z => by simpa [W.ht_eq] using h _ (W.bdl_iff.2 z), fun h Z z => ?_⟩
  obtain ⟨Z, b, rfl⟩ := exists_small W z
  simpa [W.ht_eq] using h Z b

theorem bundle_of_const₂ (x : v.const X) : v.Subbundle₃ X := (v.const_iff.1 x).1

theorem ht_const (x : v.const X) : v.ht X = 0 := (v.const_iff.1 x).2

theorem ht_inf_le (x : v.Subbundle₃ X) (y : v.const Y) : v.ht (X ⊓ Y) ≤ v.ht X := by
  linarith [v.ht_sup_inf x (bundle_of_const₂ y), ht_const y, v.ht_nonneg (Class.sup _ x (bundle_of_const₂ y))]

theorem ht_map_le (x : v.Subbundle₃ X) (f : Mat ι κ) : v.ht (X.map f) ≤ v.ht X := by
  linarith [v.ht_exact x f, v.ht_nonneg (A := X ⊓ ker f) (by in_class)]

theorem ht_relImage_le {R : Ω.Sub (ι ⊕ κ)} (r : v.const R) (x : v.Subbundle₃ X) : v.ht (R.relImage X) ≤ v.ht X :=
  (ht_map_le (Class.inf _ (Class.comap _ x) (bundle_of_const₂ r)) _).trans ((ht_inf_le (Class.comap _ x) r).trans (v.ht_comap_le x _))

theorem ht_inf_pow (x : v.Subbundle₃ X) (k : v.Subbundle₃ K) (i : Indep X K) : v.ht (X ⊓ K.pow ι) = rk K * v.ht X + rk X * v.ht K := by
  obtain ⟨L, _, _, Q, _, _, ⟨W⟩⟩ := v.exists_small
  obtain ⟨X, a, rfl⟩ := exists_small W x
  obtain ⟨K, b, rfl⟩ := exists_small W k
  simpa [← W.ht_eq] using GaussianFoundations.ht_inf_pow a b (by simpa [Indep] using i)

theorem ht_pow (k : v.Subbundle₃ K) : v.ht (K.pow ι) = Nat.card ι * v.ht K := by
  simpa [ht_const (Class.top _)] using ht_inf_pow (X := (⊤ : Ω.Sub ι)) (Class.top _) k .top_left

theorem ht_left (x : v.Subbundle₃ X) : v.ht (X.left κ) = Nat.card κ * v.ht X := by
  obtain ⟨L, _, _, Q, _, _, ⟨W⟩⟩ := v.exists_small
  obtain ⟨X, a, rfl⟩ := exists_small W x
  simpa [← W.ht_eq] using GaussianFoundations.ht_left (κ := κ) a

theorem Below.inf_pow {R : Ω.Sub Unit} (h : Below v K U s) (k : v.Subbundle₃ K) (u : v.Subbundle₃ U) (l : K ≤ U) (r : v.const R) (i : Indep (K.prod U) R) :
    Below v ((K ⊓ R).pow κ) ((U ⊓ R).pow κ) s := by
  obtain ⟨L, _, _, Q, _, _, ⟨W⟩⟩ := v.exists_small
  obtain ⟨K, a, rfl⟩ := exists_small W k
  obtain ⟨U, b, rfl⟩ := exists_small W u
  obtain ⟨R, d, rfl⟩ := exists_small W (bundle_of_const₂ r)
  have l := W.ext.emb.le_iff.1 l
  rw [← Lax.map_prod] at i
  have t := (alike_inf_pow ⟨a, b, l⟩ ⟨d, W.ht_eq R ▸ ht_const r⟩ (by simpa only [Indep, SitedFieldEmbedding.on_iff] using i)).le ((below_iff W).1 h)
  rw [pow_unit] at t
  simpa using (below_iff W).2 ((alike_pow κ ⟨Class.inf _ a d, Class.inf _ b d, inf_le_inf_right _ l⟩).le t)

variable {c} (h : c.In v.const.toClass)
include h

theorem bundle_down (x : v.Subbundle₃ X) : v.Subbundle₃ (c.down X) := (h.mono fun _ _ _ => bundle_of_const₂).down (Class.bot _) x

theorem ht_down_le (x : v.Subbundle₃ X) (o : On c.newᶜ X) : v.ht (c.down X) ≤ v.ht X / rk U := by
  have r := c.range_along (κ := ι); have n := c.scale; have p := c.pos
  simp only [pow_bot, sup_bot_eq, bot_sup_eq, rk_bot, sub_zero] at r n p
  have e : c.down X = (c.along ι).graph.relSymm.relImage ((X ⊓ c.Q.pow ι).left _) := by
    rw [relImage_relSymm, ← Lin.Map.preimage, left_inf, Lin.Map.preimage_inf, Cancel.down, pow_bot, sup_bot_eq, left_eq_inf, pow_left]
    exact le_top.trans (Lin.Map.image_le_iff.1 (r.le.trans (pow_mono inf_le_right)))
  have b : v.Subbundle₃ (X ⊓ c.Q.pow ι) := Class.inf _ x (Class.pow _ (bundle_of_const₂ h.2))
  grw [e, ht_relImage_le (Class.relSymm _ h.along) (Class.left _ b), ht_left b, v.ht_inf_pow x h.2 (On.indep_compl c.on_Q o).symm]
  rw [le_div_iff₀ p, Nat.card_fin]; linear_combination v.ht X * n

theorem Below.down (k : Below v K U s) (b : v.Subbundle₃ K) (u : v.const U) (l : K ≤ U) (o : On S K) : Below v (c.down K) ⊤ s := by
  have big := k.inf_pow (κ := Fin c.n) b (bundle_of_const₂ u) l h.2 (On.indep (Class.prod _ o c.on_top) c.on_Q c.disjoint)
  have r := c.range; have i := c.injective
  simp only [pow_bot, sup_bot_eq, bot_sup_eq] at r i
  have e : c.down K = c.ψ.preimage (K.pow _) := by ext; simp [c.mem_down]
  have e' : c.ψ.image (c.down K) = (K ⊓ c.Q).pow _ := by rw [e, c.ψ.image_preimage, r, ← pow_inf, inf_right_comm, inf_of_le_right l]
  intro Z z lo _
  have t := big (c.ψ.image Z) (Class.relImage _ (bundle_of_const₂ h.1) z) (e' ▸ c.ψ.image_mono lo) (r ▸ c.ψ.image_mono le_top)
  have d := ht_relImage_le (Class.relSymm _ h.1) (Class.relImage _ (bundle_of_const₂ h.1) (bundle_down h b))
  rw [relImage_relSymm, ← Lin.Map.image, ← Lin.Map.preimage, c.ψ.preimage_image, Lin.Map.ker, i, sup_bot_eq] at d
  simp only [← e', c.ψ.rk_image_eq _ (c.ψ.injective_iff.2 i)] at t
  linarith [show v.ht (c.ψ.image Z) ≤ _ from ht_relImage_le h.1 z]

end Maass.Anchored.Smoothing
