import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.LatticeReduction
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub ValuedField Heights

theorem exists_perm_zone (k) {T V : Set Site} (c : T.Countable) (v : V.Countable) (d : Disjoint (zone k) T) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ g '' V ⊆ T ∪ zone k := by
  classical
  obtain ⟨e, i⟩ := Set.countable_iff_exists_injOn.1 v
  let u := (infinite_zone k).natEmbedding
  have m (n) := Set.disjoint_left.1 d (u n).2
  obtain ⟨g, h⟩ := Site.exists_extend (c.union v) (f := fun s => if s ∈ T then s else u (e s)) fun s a t b h => by
    dsimp only at h; split_ifs at h with p q q
    exacts [h, (m _ (h ▸ p)).elim, (m _ (h ▸ q)).elim, i (a.resolve_left p) (b.resolve_left q) (u.injective (Subtype.ext h))]
  refine ⟨g, fun s t => by simp [h s (.inl t), t], ?_⟩
  rintro _ ⟨s, t, rfl⟩; rw [h s (.inr t)]; split_ifs <;> simp [*]

theorem redMod_inf_pow {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {X : K.Sub ι} {Q : K.Sub Unit} {θ} (p : 0 < θ) (i : Indep X Q) :
    redMod θ (X ⊓ Q.pow ι) = redMod θ X ⊓ (redMod θ Q).pow ι := by
  rw [(Descent.redMod_inf_sup p (X := X) (Y := Q.pow ι) (by simp [excess_eq_rank_sub_rank_inf₂, ← red.map_inf_pow i])).1, Lax.map_pow]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {ι : Type} [Finite ι] {A : Set Site} {d Θ ρ ε : ℝ}

theorem neutral_emb : Hall.Neutral 𝓛.neutral (𝓛.emb 0) := fun _ _ _ _ x y => by simpa using 𝓛.red_sup x y

def neutralRed : PartialFieldEmb 𝓛.neutral 𝓛.K.Res :=
  ((red.comp (𝓛.emb 0).toPoint).toPPoint 𝓛.neutral).toPartialFieldEmb fun _ _ _ _ x y => (congrArg rk (𝓛.red_sup x y)).le.trans' (by simp [-Hom.map_sup])

theorem reduction_mem_overfield {X : 𝓛.K.Sub ι} (x : old (𝓛.neutral.image (𝓛.emb 0)) X) : old (neutralRed 𝓛).range (red X) := by
  refine (𝓛.neutral_isRich.image _).value_mem_overfield (y := red.toPPoint ⊤) (σ := (red.toPPoint _).toPartialFieldEmb ?_) ⟨le_top, fun _ => rfl⟩ ?_ trivial x
  · rintro _ _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact (red.rk_eq _).ge.trans (congrArg rk (neutral_emb 𝓛 x y)).le
  · rintro _ _ _ ⟨X, x, rfl⟩; exact ⟨X, x, rfl⟩

theorem emb_zero_mem_closure_neutral_image (X : E.Sub ι) : old (𝓛.neutral.image (𝓛.emb 0)) (𝓛.emb 0 X) := (𝓛.neutral_isRich.exchangeable_image_iff _).2 (𝓛.const_compatibility X)

theorem exists_compl {X : E.Sub ι} (c : A.Countable) (o : On Aᶜ X) : ∃ G, 𝓛.neutral G ∧ On Aᶜ G ∧ IsCompl (ValuedField.red (𝓛.emb 0 X)) (ValuedField.red (𝓛.emb 0 G)) := by
  obtain ⟨_, ⟨G, n, rfl⟩, ⟨T, l, c, f⟩, h⟩ := (𝓛.neutral_isRich.range (neutralRed 𝓛)).exists_isCompl_off (reduction_mem_overfield 𝓛 (emb_zero_mem_closure_neutral_image 𝓛 X)) c (red.on ((𝓛.emb 0).toPoint.on o))
  exact ⟨G, n, ⟨T, l, c, fun g x => ((neutralRed 𝓛).eq_iff (𝓛.neutral.perm_mem g n) n).1 (((neutralRed 𝓛).map_perm g n).trans (f g x))⟩, h⟩

theorem exists_relations (X R : E.Sub Unit) (p : 0 < d) (l : 2 * d ≤ Θ) : ∃ G, 𝓛.neutral G ∧
    excMod d (𝓛.emb 0 (X ⊓ (R ⊔ G))) (𝓛.emb 0 R) = 0 ∧ (Θ - 2 * d) * exc X (R ⊔ G) ≤ Θ * excMod Θ (𝓛.emb 0 X) (𝓛.emb 0 R) := by
  set e := 𝓛.emb 0
  let M := lat (e X) ⊔ lat (e R)
  let T : 𝓛.K.Sub ((Unit ⊕ Unit) ⊕ Unit) := (e (X.prod R)).comap .fst ⊓ (scalarRel (-d)).comap (.pair ((.fst + .snd : Mat _ Unit).comp .fst) .snd)
  have eq : lead d M = (red T).map .snd := by
    have m : M = (lat (e (X.prod R))).map (.fst + .snd) := by simp [M, Lin.Sub.sup_eq_map]
    rw [← fib_lat_map, lead, ← fib_inf_ball, twist_eq_relImage, m]; congr 1; ext x
    simp only [T, lat, Hom.map_inf, Hom.map_comap, mem_map_snd]
    generalize sub (e (X.prod R)) = P, (.fst + .snd : Mat (Unit ⊕ Unit) Unit) = f, sub (scalarRel (-d) : 𝓛.K.Sub (Unit ⊕ Unit)) = G
    rw [← ball_prod (ι := Unit ⊕ Unit)]; simp [Lin.Sub.Rel, -ball_prod]; grind
  have t : old (𝓛.neutral.image e) T :=
    have := emb_zero_mem_closure_neutral_image 𝓛 (X.prod R)
    have : old (𝓛.neutral.image e) (scalarRel (-d) : 𝓛.K.Sub (Unit ⊕ Unit)) :=
      Nullstellensatz.Constants.baseConstantPart_iff.2 fun _ _ => Nullstellensatz.Constants.follows_of_on (on_scalarRel _ _)
    by unfold T; in_class
  obtain ⟨_, ⟨G, n, rfl⟩, (h : IsCompl _ (red (e G)))⟩ := (𝓛.neutral_isRich.range (neutralRed 𝓛)).exists_isCompl (Class.map _ (f := .snd) (reduction_mem_overfield 𝓛 t))
  rw [← eq] at h
  have r : red (e R) ≤ lead d M := (lead_lat _ p.le).ge.trans (lead_mono le_rfl le_sup_right)
  have s := red_sup_of_disjoint' (h.disjoint.mono_left r)
  have z : lat (e G) ⊓ M ≤ ⊥ ⊔ ball d := le_sup_ball_of_lead bot_le fun u l => by
    grw [lead_inf_le, l, lead_lat _ p.le, h.symm.inf_eq_bot]; simp
  refine ⟨G, n, (excMod_eq_zero p).2 ?_, ?_⟩
  · calc _ ≤ (lat (e R) ⊔ lat (e G)) ⊓ M := by rw [← lat_sup s]; exact le_inf (by gcongr; simp) (le_sup_of_le_left (by gcongr; simp))
      _ ≤ _ := by rw [sup_inf_assoc_of_le _ le_sup_right]; exact sup_le_sup inf_le_left (by simpa using z)
  have a := mul_excess_lead_le M (sub (e R) ⊔ ball Θ) (s := d) (t := Θ - d) (by linarith) (by dsimp only [M]; within)
  rw [lead_sup_ball _ (by linarith), lead_sub, excess_of_ge₂ r, len_sup_of_le (le_sup_of_le_left inf_le_left), ← mul_excMod _ _ (by linarith)] at a
  have b := congrArg rk s; have c := rk_sup_add_inf (red (e R)) (red (e G)); have f := rk_sup_add_inf (lead d M) (red (e G))
  rw [← Hom.map_sup] at b
  simp only [h.sup_eq_top, h.inf_eq_bot, (h.disjoint.mono_left r).eq_bot, Spec.rk_eq, Emb.rk_eq, rk_top, rk_bot] at a b c f
  exact a.trans' (mul_le_mul (by linarith) (by unfold exc; linarith [rk_le_card (X ⊔ (R ⊔ G))]) (exc_nonneg ..) (by linarith))

theorem exists_matrix (α : Type) [Fintype α] (p : 0 ≤ ρ) (e0 : 0 < ε) : ∃ M : E.Sub α, 𝓛.neutral M ∧ On (zone 5) M ∧ rk M ≤ ρ ∧
    ∀ θ > 0, ∀ (X : 𝓛.K.Sub Unit) (A : α → 𝓛.K.Sub Unit) (c), On (zone 5)ᶜ X → (∀ k, On (zone 5)ᶜ (A k)) →
      (∀ J, c ≤ ρ * exc (redMod θ X) J + ∑ k, exc J (redMod θ (A k))) → c ≤ excMod θ (X.tens (𝓛.emb 0 M)) (kernels A) + ε := by
  obtain ⟨M, Q, cQ, -, n, o, -, r, H⟩ := exists_hall_uniform' (K := 𝓛.K) (β := Unit) (N := (⊤ : E.Sub α)) (r := min ρ (Fintype.card α)) 𝓛.neutral_isRich
    (fun _ _ X _ => 𝓛.const_compatibility X) (Class.top _) (Class.top _) Set.countable_empty Set.countable_empty (by positivity) (by simp) e0
    (ι := fun _ => Unit) fun _ => relOfMat (1 : Mat (Unit × α) (Unit × α))
  rw [Set.empty_union] at o H
  have key θ (t : 0 < θ) (X : 𝓛.K.Sub Unit) (A : α → 𝓛.K.Sub Unit) c (x : On Qᶜ X) (a : ∀ k, On Qᶜ (A k))
      (h : ∀ J, c ≤ ρ * exc (redMod θ X) J + ∑ k, exc J (redMod θ (A k))) : c ≤ excMod θ (X.tens (𝓛.emb 0 M)) (kernels A) + ε := by
    have h (Y) (l : Y ≤ lat X) (w : lat X ≲ Y) : θ * c ≤ ρ * len (lat X) Y + ∑ k, len Y (sub (A k) ⊔ ball θ) := by
      have := h (fibMod θ Y)
      simp only [← fibMod_sub, excess_fibMod _ _ t, inf_of_le_left (l.trans inf_le_right), ← Finset.sum_div, ← mul_div_assoc, ← add_div, le_div_iff₀' t] at this
      exact this.trans (by rw [← lat]; gcongr; simp)
    have eq : sub (kernels A) ⊔ ball θ = kernels fun k => sub (A k) ⊔ ball θ := by
      rw [map_kernels, show (ball θ : 𝓛.K.Mod (Unit × α)) = kernels fun _ => ball θ by ext; simp [kernels, ball, Unique.forall_iff]]
      simp only [kernels, ← reindex_sup, ← pi_sup]
    have k : On Qᶜ (kernels A) := by unfold kernels; in_class
    have := H _ () (lat X) (sub (kernels A) ⊔ ball θ) (sub (kernels A) ⊔ ball θ) θ (neutral_emb 𝓛) (by sites) (by sites) (by simp) t.le
      (le_sup_of_le_right <| by rw [lat_product_lat (by simp), twist_lat]; simp)
    rw [lat_product_lat (On.indep_compl ((𝓛.emb 0).on_iff.2 o) x).symm, ← mul_excMod] at this
    refine le_of_mul_le_mul_left (le_trans (le_hallLen' fun Y l w _ => ?_) (this.trans_eq (by ring))) t
    have u : len (Y ⊡ lat (𝓛.emb 0 (⊤ : E.Sub α))) (sub (kernels A) ⊔ ball θ) = ∑ k, len Y (sub (A k) ⊔ ball θ) := by
      rw [eq, ← len_pi _ _ fun _ => by within, ← len_reindex (.prodComm α Unit) _ _ (.pi fun _ => by within)]; simp; congr 1; ext; simp
    rw [u]
    obtain i | i := min_choice ρ (Fintype.card α) <;> rw [i]
    · exact h Y l w
    grw [h _ le_rfl .rfl, Finset.sum_le_sum fun k _ => len_triangle (lat X) Y (sub (A k) ⊔ ball θ) w]; simp [Finset.sum_add_distrib]
  obtain ⟨g, -, i⟩ := exists_perm_zone 5 Set.countable_empty cQ (by simp)
  rw [Set.empty_union] at i
  have off {X : 𝓛.K.Sub Unit} (x : On (zone 5)ᶜ X) : On Qᶜ (perm g⁻¹ X) := on_perm.2 (On.mono x fun s n m => n (i ⟨_, m, by simp⟩))
  refine ⟨perm g M, 𝓛.neutral.perm_mem g n, On.mono (On.image o g) i, by simp [r], fun θ t X A c x a h => ?_⟩
  convert key θ t _ _ c (off x) (off <| a ·) fun J => ?_ using 2
  · rw [← excMod_perm _ _ θ g⁻¹]; simp
  · convert h (perm g J) using 3 <;> rw [← (perm g).excess_hom_eq] <;> simp

end RankTwoForms.Lift.Near
