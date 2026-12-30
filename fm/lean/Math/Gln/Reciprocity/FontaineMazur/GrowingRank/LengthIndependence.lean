import Gln.Reciprocity.FontaineMazur.GrowingRank.OrdinaryLattice
import Gln.Reciprocity.FontaineMazur.GrowingRank.SimilarLatticeConfigurations

noncomputable section

open Filter Topology NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format
open Fintype (card)

namespace FontaineMazurTheory.Formats

variable {F : Type} [Field F] [NumberField F] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F}
  (Φ : Formats G V) {α β γ μ : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] [∀ h, Fintype (γ h)] [∀ h, Fintype (μ h)]
  (p : ∀ h, Placement (α h)) (q : ∀ h, Placement (β h)) {𝔭 : HeightOneSpectrum (𝓞 F)} {J : Type*}
  {L A : ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)} {Z : J → ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)} {θ : ℝ}

def IsFactor (r : ∀ h, Placement (γ h)) (e : ∀ h, β h × α h ≃ γ h) (f : ℕ ↪ ℕ) : Prop :=
  ∀ U, Moderate U → Φ.sub r (fun h => copies (e h) (U h)) = (G.rename f).sub (Φ.sub p U)

theorem isFactor_left : Φ.IsFactor p (fun h => (p h).prod (q h)) (fun _ => .prodComm ..) IndexRelabelling.even :=
  fun _ hU => G.left_eq ▸ Φ.sub_left p q hU

theorem isFactor_right : Φ.IsFactor q (fun h => (p h).prod (q h)) (fun _ => .refl _) IndexRelabelling.odd :=
  fun _ hU => G.right_eq ▸ Φ.sub_right p q hU

def onBlocks {ι κ ν : Type} (e : ν → ι → κ) (L : Submodule (𝓞 F) (ι → 𝓞 F)) : Submodule (𝓞 F) (κ → 𝓞 F) :=
  ⨅ k, L.comap (.funLeft _ _ (e k))

omit [NumberField F] in
theorem mem_onBlocks {ι κ ν : Type} {e : ν → ι → κ} {L : Submodule (𝓞 F) _} {x} : x ∈ onBlocks e L ↔ ∀ k, (fun i => x (e k i)) ∈ L :=
  Submodule.mem_iInf _

omit [NumberField F] [∀ h, Fintype (α h)] [∀ h, Fintype (γ h)] [∀ h, Fintype (μ h)] in
theorem _root_.FontaineMazurTheory.Format.Bounded.onBlocks (hL : Bounded 𝔭 L) (e : ∀ h, μ h → α h → γ h) : Bounded 𝔭 fun h => onBlocks (e h) (L h) :=
  hL.imp fun _ h => h.mono fun _ h => le_iInf fun _ => (Submodule.smul_top_le_comap_smul_top ..).trans (Submodule.comap_mono h)

omit [NumberField F] [∀ h, Fintype (α h)] [∀ h, Fintype (γ h)] [∀ h, Fintype (β h)] in
theorem _root_.FontaineMazurTheory.Format.Bounded.copies (hL : Bounded 𝔭 L) (e : ∀ h, β h × α h ≃ γ h) : Bounded 𝔭 fun h => copies (e h) (L h) :=
  hL.onBlocks fun h k i => e h (k, i)

section Factor

variable [Narrow α] [Narrow γ] {Φ p q} {r : ∀ h, Placement (γ h)} {e : ∀ h, β h × α h ≃ γ h} {f g : ℕ ↪ ℕ}

theorem IsFactor.lat_copies (factor : Φ.IsFactor p r e f) (hL : Bounded 𝔭 L) :
    Φ.lat r 𝔭 (fun h => copies (e h) (L h)) = (G.rename f).lat (Φ.lat p 𝔭 L) := by
  have isometry : Isometry (G.rename f).lat := .of_dist_eq fun _ _ => by
    simp only [MetricLattice.dist_eq, ← SupHomClass.map_sup, ← InfHomClass.map_inf, Embedding.val_lat]
  refine eq_of_le_of_val_le (Φ.le_map_lat p hL isometry.continuous (map_inf _) fun U d hU pos le => ?_) (ge_of_eq (neg_injective ?_))
  · refine (Φ.lat_le_red r (hL.copies e) (hU.copies e) pos (le.mono fun h le x hx => ?_)).trans_eq ?_
    · choose y hy z hz eq using fun k => Submodule.mem_sup.1 (le (mem_copies.1 hx k))
      refine Submodule.mem_sup.2 ⟨fun k => y ((e h).symm k).1 ((e h).symm k).2, mem_points.2 (mem_copies.2 fun k => ?_),
        fun k => z ((e h).symm k).1 ((e h).symm k).2, mem_smul_top.2 fun _ => mem_smul_top.1 (hz _) _,
        funext fun k => by simpa using congrFun (eq ((e h).symm k).1) ((e h).symm k).2⟩
      simpa [Function.comp_def] using mem_points.1 (hy k)
    · simp only [factor U hU, Bundle.Sub.red, Embedding.lat_cut, Embedding.lat_vadd, Embedding.lat_o]
  rw [Embedding.val_lat]
  refine tendsto_nhds_unique ((Φ.tendsto_length r (hL.copies e)).congr fun h => ?_) (Φ.tendsto_length p hL)
  have : Nonempty (β h) := (r h).nonempty.map fun k => ((e h).symm k).1
  simp only [length, colength_copies, ← Fintype.card_congr (e h), Fintype.card_prod, Nat.cast_mul]
  field_simp

theorem IsFactor.similar (factor : Φ.IsFactor p r e f) (other : Φ.IsFactor q r (fun h => (Equiv.prodComm ..).trans (e h)) g)
    (ne : ∀ m n, f m ≠ g n) (m : ∀ h, μ h ↪ β h) (lim : Tendsto (fun h => (card (μ h) / card (β h) : ℝ)) atTop (𝓝 θ))
    (hA : Bounded 𝔭 A) (le : ∀ j, A ≤ Z j) :
    Similar θ (Φ.lat p 𝔭 A) (fun j => Φ.lat p 𝔭 (Z j)) (Φ.lat r 𝔭 fun h => onBlocks (fun k i => e h (m h k, i)) (A h))
      fun j => Φ.lat r 𝔭 fun h => onBlocks (fun k i => e h (m h k, i)) (Z j h) := by
  classical
  obtain ⟨d, above, pos⟩ := (hA.eventually.and (eventually_ge_atTop 0)).exists
  let T (h) : Submodule F (β h → F) := LinearMap.ker (.funLeft F F (m h))
  have hT : Moderate T := (Moderate.pi fun h => Set.range (m h)).congr (.of_forall fun h => Submodule.ext fun x =>
    Set.forall_mem_range.trans funext_iff.symm)
  have dim : val (Φ.sub q T) = 1 - θ := Φ.val_sub_eq q hT <| (lim.const_sub 1).congr fun h => by
    have := (q h).nonempty
    have eq := (LinearMap.funLeft F F (m h)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ (m h).injective), finrank_top,
      Module.finrank_pi, Module.finrank_pi] at eq
    rw [one_sub_div (by positivity), ← eq, Nat.cast_add, add_sub_cancel_left]
  have key {L} (le : A ≤ L) : (G.rename f).lat (Φ.lat p 𝔭 L) ⊔ ((G.rename g).sub (Φ.sub q T)).red (d • V 𝔭) =
      Φ.lat r 𝔭 fun h => onBlocks (fun k i => e h (m h k, i)) (L h) := by
    have hL : Bounded 𝔭 L := hA.mono (.of_forall le)
    rw [← factor.lat_copies hL, ← other T hT, ← Φ.lat_reduce r (hT.copies _) pos, ← Φ.lat_sup r (hL.copies e) (bounded_reduce ..)]
    refine Φ.lat_congr r (above.mono fun h above => ?_)
    have mem {x} : x ∈ points (copies ((Equiv.prodComm ..).trans (e h)) (T h)) ↔ ∀ i k, x (e h (m h k, i)) = 0 := by
      simp [mem_points, T, funext_iff]
    refine le_antisymm (sup_le (fun x hx => mem_onBlocks.2 fun _ => mem_copies.1 hx _) (sup_le
      (fun x hx => mem_onBlocks.2 fun k => by simp only [mem.1 hx]; exact zero_mem _)
      fun x hx => mem_onBlocks.2 fun k => le h (above (mem_smul_top.2 fun _ => mem_smul_top.1 hx _)))) fun x hx => ?_
    refine Submodule.mem_sup.2 ⟨fun k => if ((e h).symm k).1 ∈ Set.range (m h) then x k else 0, mem_copies.2 fun k => ?_,
      _, Submodule.mem_sup_left (mem.2 ?_), add_sub_cancel ..⟩
    · by_cases c : k ∈ Set.range (m h) <;> simp only [Equiv.symm_apply_apply, c, ite_true, ite_false]
      exacts [c.choose_spec ▸ mem_onBlocks.1 hx _, zero_mem _]
    · simp
  have low : -(d • V 𝔭) +ᵥ G.o ≤ Φ.lat p 𝔭 A := (Bundle.Sub.le_cut ..).trans <| (Φ.lat_reduce p .bot pos).ge.trans <|
    Φ.lat_mono p (bounded_reduce ..) (above.mono fun _ => (reduce_bot _).trans_le)
  simpa only [key le_rfl, key (le _), dim, sub_sub_cancel] using
    similar_quotient ne ⟨low, Φ.lat_le_o p hA⟩ (fun j => Φ.lat_le_o p (hA.mono (.of_forall (le j)))) (Φ.sub q T)

end Factor

variable [Narrow α] [Narrow β]

theorem similar_inf {B} (hA : Bounded 𝔭 A) (hB : Bounded 𝔭 B) (le : ∀ j, A ≤ Z j) (onto : ∀ j, Z j ≤ B ⊔ A) :
    Similar 1 (Φ.lat p 𝔭 (B ⊓ A)) (fun j => Φ.lat p 𝔭 (B ⊓ Z j)) (Φ.lat p 𝔭 A) fun j => Φ.lat p 𝔭 (Z j) := by
  have hZ (j) := hB.inf (hA.mono (.of_forall (le j)))
  have eq (j) : B ⊓ Z j ⊔ A = Z j := funext fun h => by
    rw [Pi.sup_apply, Pi.inf_apply, inf_comm, inf_sup_assoc_of_le _ (le j h)]
    exact inf_eq_left.2 (onto j h)
  simpa only [← Φ.lat_inf p hB hA, ← Φ.lat_sup p (hZ _) hA, eq] using
    similar_transpose (C := Φ.lat p 𝔭 A) fun j => Φ.lat_mono p (L' := B) (hZ j) (.of_forall fun _ => inf_le_left)

theorem similar {Q : ℝ → Type*} [∀ h, AddCommGroup (Q h)] [∀ h, Module (𝓞 F) (Q h)] (ψ : ∀ h, (α h → 𝓞 F) →ₗ[𝓞 F] Q h)
    (ψ' : ∀ h, (β h → 𝓞 F) →ₗ[𝓞 F] Q h) (hψ : Bounded 𝔭 fun h => LinearMap.ker (ψ h)) (hψ' : Bounded 𝔭 fun h => LinearMap.ker (ψ' h))
    (pos : 0 < θ) (lim : Tendsto (fun h => (card (α h) / card (β h) : ℝ)) atTop (𝓝 θ)) (N : J → ∀ h, Submodule (𝓞 F) (Q h))
    (le : ∀ j h, N j h ≤ LinearMap.range (ψ h)) (le' : ∀ j h, N j h ≤ LinearMap.range (ψ' h)) :
    Similar θ (Φ.lat p 𝔭 fun h => LinearMap.ker (ψ h)) (fun j => Φ.lat p 𝔭 fun h => (N j h).comap (ψ h))
      (Φ.lat q 𝔭 fun h => LinearMap.ker (ψ' h)) fun j => Φ.lat q 𝔭 fun h => (N j h).comap (ψ' h) := by
  let μ (h) := Fin (min (card (α h)) (card (β h)))
  have a (h) : μ h ↪ α h := (Function.Embedding.nonempty_of_card_le (by simp [μ])).some
  have b (h) : μ h ↪ β h := (Function.Embedding.nonempty_of_card_le (by simp [μ])).some
  have := fun h => (p h).nonempty
  have := fun h => (q h).nonempty
  have limb : Tendsto (fun h => (card (μ h) / card (β h) : ℝ)) atTop (𝓝 (min θ 1)) :=
    (lim.min tendsto_const_nhds).congr fun h => by simp [μ, ← min_div_div_right]
  have galoisLimitsAndTwists_holds : Tendsto (fun h => (card (μ h) / card (α h) : ℝ)) atTop (𝓝 (min θ 1 / θ)) :=
    (limb.div lim pos.ne').congr fun h => div_div_div_cancel_right₀ (by positivity) ..
  have half (c : Bool) {A} {Z : J → _} :=
    (Φ.isFactor_left (fun h => (p h).prod (q h)) fun _ => (default : Placement Bool)).similar (𝔭 := 𝔭) (A := A) (Z := Z)
      (μ := fun _ => Unit) (θ := 2⁻¹) (Φ.isFactor_right (fun h => (p h).prod (q h)) fun _ => default)
      Move.even_ne_odd (fun _ => .punit c) (by simp)
  have mono {ι κ ν : Type} (e : ν → ι → κ) : Monotone (onBlocks (F := F) e) := fun _ _ h => iInf_mono fun _ => Submodule.comap_mono h
  have first := ((Φ.isFactor_left p q).similar (Z := fun j h => (N j h).comap (ψ h)) (Φ.isFactor_right p q) Move.even_ne_odd b limb hψ
    fun _ _ => LinearMap.ker_le_comap _).trans (half true (hψ.onBlocks _) fun _ _ => mono _ (LinearMap.ker_le_comap _))
  have second := ((Φ.isFactor_right p q).similar (Z := fun j h => (N j h).comap (ψ' h)) (Φ.isFactor_left p q)
    (fun _ _ => (Move.even_ne_odd _ _).symm) a galoisLimitsAndTwists_holds hψ' fun _ _ => LinearMap.ker_le_comap _).trans
    (half false (hψ'.onBlocks _) fun _ _ => mono _ (LinearMap.ker_le_comap _))
  let r (h) := ((p h).prod (q h)).prod (default : Placement Bool)
  let Ψ (c : Bool) (h) (k : μ h) : ((α h × β h) × Bool → 𝓞 F) →ₗ[𝓞 F] Q h :=
    bif c then ψ h ∘ₗ .funLeft _ _ fun i => ((i, b h k), true) else ψ' h ∘ₗ .funLeft _ _ fun i => ((a h k, i), false)
  let E (c) (N : ∀ h, Submodule (𝓞 F) (Q h)) (h) := ⨅ k, (N h).comap (Ψ c h k)
  let B (h) := ⨅ k, LinearMap.eqLocus (Ψ true h k) (Ψ false h k)
  simp only [onBlocks, Submodule.comap_iInf, Function.Embedding.punit, Function.Embedding.coeFn_mk, iInf_const] at first second
  change Similar _ _ _ (Φ.lat r 𝔭 (E true ⊥)) fun j => Φ.lat r 𝔭 (E true (N j)) at first
  change Similar _ _ _ (Φ.lat r 𝔭 (E false ⊥)) fun j => Φ.lat r 𝔭 (E false (N j)) at second
  have hE : ∀ c, Bounded 𝔭 (E c ⊥) := Bool.rec (hψ'.onBlocks fun h k i => ((a h k, i), false)) (hψ.onBlocks fun h k i => ((i, b h k), true))
  have hB : Bounded 𝔭 B := ((hE true).inf (hE false)).mono (.of_forall fun h x hx => by simp_all [E, B])
  have same (N) : B ⊓ E true N = B ⊓ E false N := funext fun h => Submodule.ext fun x => by simp +contextual [B, E]
  have graph (c) := Φ.similar_inf r (Z := fun j => E c (N j)) (hE c) hB (fun j h => iInf_mono fun _ => Submodule.comap_mono bot_le)
    fun j h x hx => by
      choose u hu using fun k => le j h ((Submodule.mem_iInf _).1 hx k)
      choose v hv using fun k => le' j h ((Submodule.mem_iInf _).1 hx k)
      obtain ⟨y, hy⟩ : ∃ y, ∀ c' k, Ψ c' h k y = Ψ c h k x :=
        ⟨fun i => bif i.2 then Function.extend (b h) u 0 i.1.2 i.1.1 else Function.extend (a h) v 0 i.1.1 i.1.2,
          Bool.rec (fun k => (congrArg (ψ' h) ((a h).injective.extend_apply v 0 k)).trans (hv k))
            fun k => (congrArg (ψ h) ((b h).injective.extend_apply u 0 k)).trans (hu k)⟩
      exact Submodule.mem_sup.2 ⟨y, by simp [B, hy], x - y, by simp [E, hy], add_sub_cancel ..⟩
  intro τ
  have eq := (first τ).symm.trans (graph true τ)
  simp only [same] at eq
  rw [← graph false τ, second τ] at eq
  have : 0 < min θ 1 := by positivity
  field_simp at eq
  linarith

end FontaineMazurTheory.Formats
