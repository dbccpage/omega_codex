import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ReductionToConstants
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RowCommutation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RelationTransfer

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {Ω Λ W ι κ α : Type} [Ring Λ] [AddCommGroup W] [Module Λ W]
  [Fintype κ] [Fintype Ω] [Fintype ι] [Fintype α] {G : Gauge Λ}

def sectionSiteEmbedding₂ : Site ↪ Site := even.trans spare

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000
variable {ν : Bool → ℝ} {τ : Bool → ℚ} (const : consts M.X.Lim →+* Module.End Λ W) {a : DirectImageDegrees Q mem} {X 𝔟 𝔪 : Ω → Gens (Q.square mem).R} {r ε : ℝ≥0∞}
  {U : ι → Submodule Λ (κ → W)}

theorem DirectImageDegrees.CopiesNearlyGenerated.nearlyGeneratedBy_copies {Ω' : Type} [Fintype Ω'] {N} (h : a.CopiesNearlyGenerated 𝔪 𝔟 𝔪 N r ε) (ne : a.𝓣.Nonempty) (sa : ∀ ω, Spans 𝕊 (𝔪 ω)) (sb : ∀ ω, Spans 𝕊 (𝔟 ω)) (e : Ω' ≃ Ω × Fin N) :
    a.NearlyGeneratedBy (fun x => 𝔪 (e x).1) (fun x => 𝔟 (e x).1) (fun x => 𝔪 (e x).1) r ε := by
  obtain ⟨N₀, k, F, r₀, ε₀, rfl, cheap, few, small⟩ := h
  have := ne.to_subtype
  let η (T : a.𝓣) := ∑ x, (𝕊).space₂.excess (𝔪 x.1) (F x ∪ 𝔟 x.1) (a.D T)
  replace cheap := cheap.refine (η := ⨆ T, η T) (𝔞' := (𝔪 ·.1)) (𝔟' := (𝔟 ·.1)) (𝔠' := (𝔪 ·.1)) id (fun x => sa x.1) (fun x => sb x.1) (fun _ => subset_rfl) (fun _ => subset_rfl) fun T m => by
    rw [gap_id]; exact le_iSup η ⟨T, m⟩
  obtain ⟨e', same⟩ : ∃ e' : Ω' ≃ (Ω × Fin (k + 1)) × Fin N₀, ∀ x, (e' x).1.1 = (e x).1 :=
    ⟨e.trans (((Equiv.refl Ω).prodCongr (finProdFinEquiv.symm.trans (.prodComm ..))).trans (Equiv.prodAssoc ..).symm), fun _ => rfl⟩
  replace cheap := DirectImageDegrees.NearlyGeneratedBy.pi (fun _ : Fin N₀ => cheap) e'
  simp only [same] at cheap
  refine cheap.mono (by rwa [Fintype.card_fin]) ?_
  rw [Fintype.card_fin, ENNReal.mul_iSup, ENNReal.iSup_add, ENNReal.mul_iSup]; exact iSup_le fun T => small T T.2

theorem DirectImageDegrees.CopiesNearlyGenerated.eventually_le {N} (h : a.CopiesNearlyGenerated X 𝔟 𝔪 N r ε) (sb : ∀ ω, Spans 𝕊 (𝔟 ω)) (ey : a.y = true) (eν : a.ν = ν true) (eτ : a.τ = τ true) :
    ∀ᶠ s in stages Q mem ν τ, ∀ ⦃P : SubquotientModule₂ ℚ M.X.Lim Λ⦄ ⦃G m⦄, P.Over s.𝓡 → (P.mod P.top ⊥).Thick s.𝓡 G 𝕐 {0} m → ∀ T ∈ a.𝓣, ∀ Y : Ω → Submodule Λ P.V,
      let I (A) (Z : ℚ → Submodule Λ P.V) := (P.box (s.Φ true)).ideal A (Z ·.2) (a.t, T)
      (∀ ω 𝔞 𝔞', G (Y ω) (I (s.cut 𝔞) P.top ⊔ I (s.cut 𝔞') P.top) ≤ m * (.ofReal (ν true / M.X.tower.v) * (𝕊).space₂.excess (X ω) (gens (s.cut 𝔞 ∪ s.cut 𝔞')) (deg (a.t, T)))) →
      N * ∑ ω, G (Y ω) (I (s.cut (𝔟 ω)) P.top ⊔ I (s.cut (𝔪 ω)) P.bot) ≤ m * ε + r * P.len G (T - a.w) := by
  obtain ⟨N₀, k, F, r₀, ε₀, rfl, cheap, few, small⟩ := h
  have ⟨F₀, _, _, holds, sets⟩ := cheap
  filter_upwards [cheap.eventually_le (Λ := Λ) ey eν eτ, eventually_all.2 fun ω => (sb ω).eventually_full,
    eventually_all.2 fun x => stages_square (Graded.eventually_subset (holds.1 x) (holds.2 x))] with s le full inside P G m o thick T mT Y I below
  refine le_trans ?_ (add_le_add (mul_le_mul_right (small T mT) _) (mul_le_mul_left few _))
  have each (x : Ω × Fin (k + 1)) : G (Y x.1) (I (s.cut (𝔟 x.1)) P.top ⊔ I (s.cut (𝔪 x.1)) P.bot) ≤
      m * (a.c * (𝕊).space₂.excess (X x.1) (F x ∪ 𝔟 x.1) (a.D T)) + G (I (s.cut (F x)) P.top) (I (s.cut (𝔟 x.1)) P.top ⊔ I (s.cut (𝔪 x.1)) P.bot) := by
    refine (G.triangle ..).trans (add_le_add ((below x.1 (F x) (𝔟 x.1)).trans ?_) ?_)
    · rw [DirectImageDegrees.c, DirectImageDegrees.D, ey, eν]
      refine mul_le_mul_right (mul_le_mul_right (excess_le_of_right_eq_zero (nonpos_iff_eq_zero.1 ?_)) _) _
      rw [gens, Set.image_union]
      exact (excess_union_le₂ ..).trans (add_nonpos (((𝕊).space₂.excess_mono subset_rfl (Set.image_mono (Set.subset_inter (sets x).2.1 fun _ m => inside x (.inl (.inl m))))).trans
        ((sets x).1 _).le) (full ..).le)
    · exact (G.sup_le_add ..).trans (add_le_of_nonpos_right (G.eq_zero le_sup_left).le)
  have := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x).trans (Finset.sum_add_distrib.trans_le (add_le_add le_rfl (le o thick T mT)))
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type_right] at this
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right this N₀).trans_eq (by ring))
  dsimp only; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

namespace Stage
variable (s : Stage Q mem ν τ)

def ideal (𝔞 : Gens (𝕊).R) (Z : ℚ × ℚ → Submodule Λ W) : ℚ × ℚ → Submodule Λ W := (SubquotientModule₂.free const (s.flat true)).ideal (s.cut 𝔞) Z

def rows (D : ι → ℚ) (q : ι → κ → M.X.Lim) (U : ι → Submodule Λ (κ → W)) (E : ℚ × ℚ) : Submodule Λ W :=
  ⨆ r, rowOf const (s.flat true) (D r, 0) (fun i => moveHom relationSites ((𝕊).fst (q r i))) (fun _ => U r) E

theorem ideal_box (y B 𝔞) (Z : ℚ × ℚ → Submodule Λ W) (D) : (s.box const y B).ideal (s.cut 𝔞) Z D = (SubquotientModule₂.free const (s.flat y)).ideal (s.cut 𝔞) Z D :=
  biSup_congr fun p m => congrArg (fun c => (Z (D - p.1)).map (const c)) (s.act_cut y m D)

theorem thick (y) {m : ℝ≥0} (l : .ofReal ((ν !y) / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) : (tensorSubquotient const (s.π y) ⊤ ⊥).Thick s.𝓡 G 𝕐 {0} m :=
  ((s.model y).thick_free const l).even (s.model y).le fun _ _ => s.full.move even

theorem below_flat {m : ℝ≥0} (l : .ofReal (ν false / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) {A B} (a : A ⊆ s.𝓢.all) (b : B ⊆ s.𝓢.all) (D) :
    G ((SubquotientModule₂.free const (s.flat true)).ideal A ⊤ D) ((SubquotientModule₂.free const (s.flat true)).ideal B ⊤ D) ≤ m * (.ofReal (ν true / M.X.tower.v) * (𝕊).space₂.excess (gens A) (gens B) (deg D)) := by
  have e {A} (a : A ⊆ s.𝓢.all) : (SubquotientModule₂.free const (s.flat true)).ideal A ⊤ D = ((SubquotientModule₂.free (const.comp (moveConsts (lift berth))) (s.π true)).box (s.Φ true)).ideal A ⊤ D :=
    biSup_congr fun p m => congrArg (fun c => Submodule.map (const c) ⊤) (model_move (s.model true) s.full berth (s.maps true (Graded.mem_sub (a m) D)))
  rw [e a, e b]; exact s.below (N := .free (const.comp (moveConsts (lift berth))) (s.π true)) ((s.model true).thick_free _ l) a b D

theorem flat_fst_moveHom_eq {a b : ℚ × ℚ} {x : M.X.Lim} (m : (𝕊).fst (moveHom sectionSiteEmbedding₂ x : M.X.Lim) ∈ s.𝓢.sec (b - a)) (y) :
    s.flat y a b ((𝕊).fst (moveHom sectionSiteEmbedding₂ x : M.X.Lim)) = s.π y (second y a) (second y b) (ev (s.Φ y a b ((𝕊).fst (moveHom sectionSiteEmbedding₂ x : M.X.Lim)))) :=
  s.flat_off y m (((lies_move sectionSiteEmbedding₂ (Nominal.lies x)).of fun g e => (map_smul (𝕊).fst g _).symm.trans (congrArg _ e)).mono (by rintro _ ⟨u, -, rfl⟩; simp [relationSites, sectionSiteEmbedding₂]))

end Stage

theorem DirectImageDegrees.NearlyGeneratedBy.exists_maps (h : a.NearlyGeneratedBy 𝔪 𝔟 𝔪 r ε) (ey : a.y = false) (eν : a.ν = ν false) (eτ : a.τ = τ false) {𝓡₀ : Graded ℚ M.X.Lim} (count : 𝓡₀.all.Countable)
    {m : ℝ≥0} (l : .ofReal (ν true / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) (shut : ∀ r, IsConstantStable const (U r)) (D : ι → ℚ) (q : ι → κ → M.X.Lim) :
    ∀ᶠ s in Layer.stages Q mem ν τ, (∀ r i, q r i ∈ s.𝓡.sec (D r) ∧ moveHom relationSites ((𝕊).fst (q r i)) ∈ s.𝓢.sec (D r, 0)) →
      ∃ (β : Type) (_ : Fintype β) (u : β → ℚ → W →ₗ[Λ] Ω → W), Fintype.card β ≤ r ∧
        (∀ k t t', ∀ x ∈ 𝓡₀.sec (t' - t), x ∈ s.𝓡.sec (t' - t) → (𝕊).fst (moveHom sectionSiteEmbedding₂ x : M.X.Lim) ∈ s.𝓢.sec ((t', a.t) - (t, a.t)) → ∀ ξ ω,
          u k t' (const (s.π false (t - a.w) (t' - a.w) (ev (ev (moveHom sectionSiteEmbedding₂ x)))) ξ) ω =
            (s.box const true ⊥).act (t, a.t) (t', a.t) ((𝕊).fst (moveHom sectionSiteEmbedding₂ x : M.X.Lim)) (u k t ξ ω)) ∧
        ∀ t ∈ a.𝓣, G (.pi .univ fun ω => s.ideal const (𝔪 ω) ⊤ (t, a.t)) ((⨆ k, Submodule.map (u k t) ⊤) ⊔ .pi .univ fun ω => s.ideal const (𝔟 ω) ⊤ (t, a.t)) ≤ m * ε ∧
          ∀ k, (rel const (s.π false) D q U (t - a.w)).map (u k t) ≤ .pi .univ fun ω => s.ideal const (𝔪 ω) (s.rows const D q U) (t, a.t) := by
  obtain ⟨y, _, _, T, w, 𝓣, _, _⟩ := a; subst ey
  have := count.to_subtype
  obtain ⟨Z, cZ, lZ⟩ := exists_lies fun p : 𝓡₀.all => p.1.2
  refine h.stages eν eτ fun {𝓢 Φ} direct cert sub count => ?_
  obtain ⟨_, -, lies⟩ := direct.lies
  obtain ⟨β, _, u, card, off, inside, le⟩ := cert.exists_off count ((cZ.image sectionSiteEmbedding₂).image even) fun ω => by
    simp only [img, ← Set.image_union]
    refine Set.forall_mem_image.2 fun p m => (lies (S := (Set.range spare)ᶜ) (Graded.mem_sub (by obtain (m | m) | m := m <;> exact m.2) _) (by obtain (m | m) | m := m <;> exact m.1.1)).mono ?_
    rintro _ (⟨v, n, rfl⟩ | ⟨v, -, rfl⟩) ⟨_, ⟨z, -, rfl⟩, e⟩
    exacts [n ⟨_, even.injective e⟩, by simp at e]
  filter_upwards [eventually_serves (Λ := Λ) sub count inside le] with 𝓡 serves s
  rintro rfl rfl rfl mq
  obtain ⟨k, lk, conj⟩ := s.mirror
  let c (D) := (k D).1 * s.flat false D D 1
  have comm {a b f} (m : f ∈ s.𝓢.sec (b - a)) : c b * s.flat false a b f = s.flat true a b f * c a := by
    rw [mul_assoc, (s.isRep _).one_mul m, ← mul_assoc, ← conj m, mul_assoc, (s.isRep _).mul_one m]
  have ideal (𝔞) (Z : ℚ → Submodule Λ W) (t) : ((tensorSubquotient const (s.π false) ⊤ ⊥).ideal (img false (s.Φ false) T (s.cut 𝔞)) Z t).map (const (c (t, T))) =
      s.ideal const 𝔞 (fun D => (Z D.1).map (const (c D))) (t, T) := by
    rw [s.ideal_pull _ _ (s.cut_subset _)]
    exact (congrArg _ (s.ideal_box const false ⊥ ..)).trans (ideal_conj const c (fun p m D => comm (Graded.mem_sub m.2 D)) ..)
  refine ⟨β, ‹_›, fun k t => .pi fun ω => const (c (t, T)) * const (s.π false (t - w) t (ev (u k ω))), card, fun j t t' x x₀ x₁ x₂ ξ ω => ?_, fun t mt => ⟨?_, fun j => ?_⟩⟩
  · have rep := (s.model false).isRep.comp (Graded.maps_hom (𝓢 := s.𝓡) (p := id) ev (s.full.move even))
    have mx : ev (moveHom sectionSiteEmbedding₂ x) ∈ s.𝓡.sec (t' - t) := s.full.move even (s.full.move _ x₁)
    have mu (t) : u j ω ∈ s.𝓡.sec (t - (t - w)) := by rw [sub_sub_cancel]; exact serves.mem j ω
    have swap := (rep.mul (a := t - w) (mu t') (by rwa [sub_sub_sub_cancel_right])).symm.trans ((congrArg (fun z => s.π false (t - w) t' (ev z))
      (((off.apply j).apply ω).apart (lies_move even (lies_move sectionSiteEmbedding₂ (lZ.apply ⟨(t' - t, x), x₀⟩))) disjoint_compl_left).comm.eq).trans (rep.mul mx (mu t)))
    have one := s.flat_other false (x := moveHom sectionSiteEmbedding₂ x) x₂ (s.full.move _ x₁) rfl
    rw [show moveHom berth (ev (moveHom sectionSiteEmbedding₂ x)) = ev (ev (moveHom sectionSiteEmbedding₂ x)) by
      simp only [ev, moveHom_apply, Variety.move_move']; exact congrArg (move · x) (Function.Embedding.ext fun _ => berth_eq (by simp [relationSites, sectionSiteEmbedding₂]))] at one
    simp only [LinearMap.pi_apply, ← Module.End.mul_apply, ← map_mul, id, show move even (move sectionSiteEmbedding₂ x) = ev (moveHom sectionSiteEmbedding₂ x) from rfl] at swap ⊢
    refine congrArg (const · ξ) (.trans ?_ (congrArg (· * _) (s.flat_fst_moveHom_eq x₂ true)))
    rw [mul_assoc (c _), swap, ← mul_assoc, ← mul_assoc (s.flat true ..), ← comm x₂]; erw [one]
    rw [← mul_assoc (c _), mul_assoc (k _).1 _ (s.flat ..), (s.isRep _).mul_one (s.𝓢.one_mem' _)]; rfl
  · refine le_trans (G.mono ?_ ?_) ((G.map_le ((const (c (t, T))).compLeft Ω) ..).trans (serves.onto (N := tensorSubquotient const (s.π false) ⊤ ⊥) (s.thick const false l) t mt))
    · intro ξ x
      have le (𝔞) : s.ideal const 𝔞 ⊤ (t, T) ≤ s.ideal const 𝔞 (fun D => Submodule.map (const (c D)) ⊤) (t, T) := SubquotientModule₂.ideal_le_iff.2 fun p m ξ _ => by
        refine Set.mem_of_eq_of_mem ?_ (SubquotientModule₂.mem_ideal (N := .free const (s.flat true)) m rfl ⟨const (k ((t, T) - p.1))⁻¹.1 ξ, trivial, rfl⟩)
        simp only [← Module.End.mul_apply, ← map_mul, c, conj (s.𝓢.one_mem' _), Units.mul_inv_cancel_right, (s.isRep _).mul_one (Graded.mem_sub m.2 _)]
      choose η m e using fun ω => (ideal (𝔪 ω) ⊤ t).ge (le _ (x ω trivial))
      exact ⟨η, fun ω _ => m ω, funext e⟩
    rw [Submodule.map_sup, Submodule.map_iSup]
    refine sup_le_sup (iSup_mono fun _ => (Submodule.map_comp ..).ge) ?_
    rintro _ ⟨ξ, x, rfl⟩ ω -; exact SubquotientModule₂.ideal_mono subset_rfl le_top ((ideal (𝔟 ω) ⊤ t).le ⟨_, x ω trivial, rfl⟩)
  have o := over_rel (s.model false) s.full shut (mq · · |>.1)
  rintro _ ⟨ξ, x, rfl⟩ ω -
  refine SubquotientModule₂.ideal_mono subset_rfl (fun E => ?_) ((ideal (𝔪 ω) (rel const (s.π false) D q U) t).le ⟨_, serves.inside j ω o o.bot t ξ x, rfl⟩)
  refine Submodule.map_le_iff_le_comap.2 (iSup_le fun r => Submodule.map_le_iff_le_comap.2 fun v x => Submodule.mem_iSup_of_mem r ⟨_, shut r (lk (E - (D r, 0))) v x, ?_⟩)
  rw [lin_left, ← lin_right]; congr 2; ext1 i
  have m := Graded.mem_sub (p := ((D r, 0), _)) (mq r i).2 E
  rw [mul_assoc, ← conj m]
  exact congrArg _ (s.flat_relationSites false m (by simpa using (mq r i).1) (sub_zero _))

theorem eventually_rows {N t T w₃} {a₃ : ι → DirectImageDegrees Q mem} {B : Ω → Set ((ℚ × ℚ) × (𝕊).R)} {r₃ ε₃ ζ} {D d : ι → ℚ} {q : Ω → ι → κ → M.X.Lim} {σ : ι → α → M.X.Lim}
    {E : ι → ℚ × ℚ} {z : ι → κ → (𝕊).R} {m : ℝ≥0} (near : a.CopiesNearlyGenerated (fun ω => (𝔪 ω).mul (gens (B ω))) 𝔟 𝔪 N r ε) (gen : ∀ r, (a₃ r).CopiesNearlyGenerated 𝔪 𝔟 𝔪 N r₃ ε₃)
    (ea : a.y = true ∧ a.ν = ν true ∧ a.τ = τ true ∧ a.t = t ∧ T ∈ a.𝓣)
    (e₃ : ∀ r, (a₃ r).y = true ∧ (a₃ r).ν = ν true ∧ (a₃ r).τ = τ true ∧ (a₃ r).t = t - D r ∧ T ∈ (a₃ r).𝓣 ∧ (a₃ r).w = w₃) (sb : ∀ ω, Spans 𝕊 (𝔟 ω))
    (off : ∀ ω, ∀ p ∈ 𝔪 ω, Lies (Set.range spare)ᶜ p.2) (mB : ∀ ω, B ω ⊆ (𝕊).graded.all ∧ (B ω).Countable) (shut : ∀ r, IsConstantStable const (U r))
    (l : .ofReal (ν false / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) (lU : ∀ r, .ofReal (ν false / M.X.tower.v) * G (U r) ⊥ ≤ m)
    (mq : ∀ ω r i, q ω r i ∈ Blur.sec M.X.Lim (D r)) (mσ : ∀ r l, σ r l ∈ Blur.sec M.X.Lim (d r)) (mz : ∀ r i, z r i ∈ (𝕊).graded.sec (E r))
    (onto : ∀ r, (𝕐).G ((𝕐).Γ (T - w₃ : ℚ)) (idealInDegree 𝕐 (.range fun l => (d r, σ r l)) (T - w₃)) ≤ ζ)
    (moves : ∀ ω r l, ∃ f ∈ (𝕊).graded.sec ((D r, d r) - E r), ∀ i, ((D r, d r), moveHom relationSites ((𝕊).fst (q ω r i) * (𝕊).snd (od (σ r l) : M.X.Lim) - z r i * od f)) ∈ B ω) :
    ∀ᶠ s in stages Q mem ν τ, ∀ Z₁ Z, (tensorSubquotient const (s.π true) ⊤ Z₁).Over s.𝓡 → (s.box const true ⊥).Stable s.𝓢 Z → (Z₁ ·.2) ≤ Z →
      (∀ r, rowOf const (s.flat true) (E r) (moveHom relationSites <| z r ·) (fun _ => U r) ≤ Z) →
      N * ∑ ω, G (s.ideal const (𝔪 ω) (s.rows const D (q ω) U) (t, T)) (s.ideal const (𝔟 ω) ⊤ (t, T) ⊔ Z (t, T)) ≤
        Fintype.card ι * (m * ε₃ + r₃ * (m * ζ)) + (m * ε + r * (tensorSubquotient const (s.π true) ⊤ Z₁).len G (T - a.w)) := by
  choose f mf moves using moves
  filter_upwards [near.eventually_le (Λ := Λ) sb ea.1 ea.2.1 ea.2.2.1, eventually_all.2 fun r => (gen r).eventually_le (Λ := Λ) sb (e₃ r).1 (e₃ r).2.1 (e₃ r).2.2.1,
    eventually_all.2 fun ω => stages_square (Graded.eventually_subset (mB ω).1 (mB ω).2),
    eventually_all.2 fun ω => eventually_all.2 fun r => eventually_all.2 fun i => stages_mem (graded_move relationSites (fst_mem (Q := Q) (mem := mem) (mq ω r i))),
    eventually_all.2 fun ω => eventually_all.2 fun r => eventually_all.2 fun l => stages_mem (graded_move relationSites (graded_move odd (mf ω r l))),
    eventually_all.2 fun r => eventually_all.2 fun i => stages_mem (graded_move relationSites (mz r i)), eventually_all.2 fun r => eventually_all.2 fun l =>
      (stages_mem₁ (mσ r l)).and (stages_mem (graded_move relationSites (snd_mem (Q := Q) (mem := mem) (s := od (σ r l)) (Image.move_mem odd (mσ r l)))))]
    with s near gen mB mq mf mz mσ Z₁ Z o stable le rows
  have rep := s.isRep true
  have box := o.pull (s.isMaps true)
  have comm {x : (𝕊).R} (l : Lies (Set.range spare)ᶜ x) (f : (𝕊).R) : Commute (moveHom relationSites f) x :=
    ((lies_move relationSites (Nominal.lies f)).apart (l.mono relationSites_subset) (by simpa using disjoint_compl_right)).comm
  let B' (ω) := {p ∈ B ω | ∃ f, moveHom relationSites f = p.2}
  let A (ω) := Set.image2 (fun p q => (p.1 + q.1, p.2 * q.2)) (s.cut (𝔪 ω)) (B' ω)
  let Y (ω) := (SubquotientModule₂.free const (s.flat true)).ideal (A ω) ⊤ (t, T)
  let Z₃ (r) := (onU const (s.π true) (odd.trans odd) (U r) ⊥).ideal (.range fun l => (d r, σ r l)) fun _ => U r
  have thick (r) := thick_onU (s.model true) s.full (shut r) (J := even) (by simp) (lU r)
  have st (r) : (onU const (s.π true) even (U r) ⊥).Stable s.𝓡 (Z₃ r) := stable_ideal (s.model true) s.full (shut r) (Set.range_subset_iff.2 fun l => (mσ r l).1)
  replace near := near o (s.thick const true l) T ea.2.2.2.2 Y fun ω 𝔞 𝔞' => by
    rw [ea.2.2.2.1]
    refine le_trans (G.anti_right ((SubquotientModule₂.ideal_union (N := .free const (s.flat true))).trans_le
      (sup_le_sup (s.ideal_box const true Z₁ 𝔞 ⊤ (t, T)).ge (s.ideal_box const true Z₁ 𝔞' ⊤ (t, T)).ge))) <|
      (s.below_flat const l (A := A ω) (Set.image2_subset_iff.2 fun p x q y => s.𝓢.mul_mem x.2 (mB ω y.1)) (Set.union_subset (s.cut_subset 𝔞) (s.cut_subset 𝔞')) _).trans <|
      mul_le_mul_right (mul_le_mul_right (excess_le_of_left_eq_zero (excess_eq_zero_of_multiples (Set.forall_mem_image.2 (Set.forall_mem_image2.2 fun p x q y => ?_)) _)) _) _
    obtain ⟨l, g, mg, c, mc, e⟩ := x.1
    obtain ⟨f, ef⟩ := y.2
    refine ⟨(g.1 + deg q.1, g.2 * q.2), Set.mem_image2_of_mem mg (Set.mem_image_of_mem (Prod.map deg id) y.1), c, by simpa only [Prod.map_fst, map_add, add_sub_add_right_eq_sub] using mc, ?_⟩
    dsimp only [Prod.map, id]; rw [← ef, ← (comm l f).eq, ← (comm (off ω g mg) f).eq, ← e, mul_assoc]
  replace gen (r) := gen r (P := onU const (s.π true) even (U r) (Z₃ r)) ((thick r).1.mod (thick r).top (st r)) (thick r) T (e₃ r).2.2.2.2.1
    (fun ω => ((onU const (s.π true) even (U r) (Z₃ r)).box (s.Φ true)).ideal (s.cut (𝔪 ω)) (fun _ => U r) ((a₃ r).t, T)) fun ω 𝔞 𝔞' =>
    (G.anti_right (SubquotientModule₂.ideal_union (N := (onU const (s.π true) even (U r) (Z₃ r)).box (s.Φ true))).le).trans <|
    (s.below (N := onU const (s.π true) even (U r) (Z₃ r)) (thick r) (s.cut_subset (𝔪 ω)) (Set.union_subset (s.cut_subset 𝔞) (s.cut_subset 𝔞')) ((a₃ r).t, T)).trans <|
      mul_le_mul_right (mul_le_mul_right (excess_le_of_left_eq_zero (excess_gens_eq_zero_of_subset_mult (A := s.cut (𝔪 ω)) (𝔞 := 𝔪 ω) Set.inter_subset_left _)) _) _
  simp only [(e₃ _).2.2.2.1, (e₃ _).2.2.2.2.2] at gen; simp only [ea.2.2.2.1] at near
  replace gen := Finset.sum_le_card_nsmul .univ _ _ fun r _ => (gen r).trans (add_le_add le_rfl (mul_le_mul_right
    ((coker_onU (s.model true) s.full (shut r) (lU r) (𝔞 := .range fun l => (d r, σ r l)) (Set.range_subset_iff.2 fun l => (mσ r l).1) (T - w₃)).trans (mul_le_mul_right (onto r) _)
      |>.trans' (le_of_eq (by simp only [SubquotientModule₂.len, SubquotientModule₂.part, map_one]; rfl))) r₃))
  rw [← Finset.mul_sum, Finset.sum_comm, nsmul_eq_mul] at gen
  refine le_trans ?_ (add_le_add gen near)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_right (Finset.sum_le_sum fun ω _ => (G.triangle _ (s.ideal const (𝔟 ω) ⊤ (t, T) ⊔ Z (t, T) ⊔ Y ω) _).trans (add_le_add ?_ ((G.self_sup ..).trans_le <|
    G.anti_right (sup_le_sup (s.ideal_box const true Z₁ (𝔟 ω) ⊤ (t, T)).le ((ideal_le_of box.bot (s.cut_subset (𝔪 ω)) (t, T)).trans (le (t, T))))))) _
  refine (G.mono_left (ideal_iSup (A := s.cut (𝔪 ω)) (.free const (s.flat true)) _ (t, T)).le).trans ((G.iSup_le_sum ..).trans (Finset.sum_le_sum fun r _ => ?_))
  have e (𝔞 Z) : (free' κ const (s.flat true)).ideal (s.cut 𝔞) Z ((t, T) - (D r, 0)) = ((onU const (s.π true) even (U r) (Z₃ r)).box (s.Φ true)).ideal (s.cut 𝔞) Z (t - D r, T) := by
    rw [Prod.mk_sub_mk, sub_zero]; exact biSup_congr fun p m => congrArg (fun c => (Z _).map ((const c).compLeft κ)) (s.act_cut true m _).symm
  have := row_le G const rep (mq ω r) (A := s.cut (𝔪 ω)) (B := s.cut (𝔟 ω)) (fun p m => ⟨m.2, fun _ => comm m.1.1 _⟩) (fun p m => ⟨m.2, fun _ => comm m.1.1 _⟩) (fun _ => U r) (Z₃ r ·.2) (t, T)
  rw [e, e, e] at this
  refine le_trans (G.anti_right (sup_le (le_sup_of_le_left le_sup_left) (iSup₂_le fun p mp => ?_))) this
  simp only [rowOf, Submodule.map_le_iff_le_comap]
  refine SubquotientModule₂.ideal_le_iff.2 (Set.forall_mem_range.2 fun l v mv => ?_)
  simp only [Submodule.mem_comap]
  generalize eD : (t, T) - p.1 = D₀
  have mp' : p.2 ∈ s.𝓢.sec ((t, T) - D₀) := eD ▸ Graded.mem_sub mp.2 _
  have key := trade const rep (mq ω r) (mσ r l).2 (mz r) (mf ω r l) (by simp) D₀ v
  simp only [← map_mul (moveHom relationSites), ← map_sub (moveHom relationSites)] at key
  have one := s.flat_relationSites true (x := od (σ r l)) (Graded.mem_sub (p := ((0, d r), _)) (mσ r l).2 (D₀ - (D r, 0))) (by simpa using! s.full.move odd (mσ r l).1) (sub_zero _)
  erw [one] at key
  simp only [← mul_assoc, fun i => rep.mul_one (Graded.mem_sub (p := ((D r, 0), _)) (mq ω r i) D₀)] at key
  rw [lin_right, ← moveHom_odd] at key
  refine Set.mem_of_eq_of_mem ((congrArg (const (s.flat true D₀ (t, T) p.2)) key).trans (map_add ..)) (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_))
  · rw [s.flat_off true mp' (mp.1.1.mono relationSites_subset)]
    exact stable mp' _ (rows r D₀ ⟨_, shut r (s.flat_lies true (Graded.mem_sub (p := (_, _)) (mf ω r l) _)) v mv, rfl⟩)
  · rw [lin_left, lin_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    simp only [Prod.mk_add_mk, add_zero, zero_add, show moveHom odd (f ω r l) = od (f ω r l) from rfl]
    rw [← rep.mul mp' (Graded.mem_sub (mB ω (moves ω r l i)) D₀)]
    exact SubquotientModule₂.mem_ideal (N := .free const (s.flat true)) (𝔞 := A ω) (Set.mem_image2_of_mem mp ⟨moves ω r l i, _, rfl⟩) (by rw [← eD, sub_sub]) trivial

end FormsAsCovers.Blur.ModuleRanks.Layer
