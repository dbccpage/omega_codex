import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FormalSheafLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FlatProduct

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Topology MulOpposite Submodule Robustness.Bridge
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Grand.Variety (emb Consts Serves late)
open QuaternionForms (Rk Gauge move moveHom lies_move)
open scoped ENNReal Pointwise
variable {P K k Φ R N : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField K] [OpField k] [OpField Φ] [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {T : Set Site}
local notation "𝔽" => X.self.Fn

namespace Robustness.Bridge
def HasRoom (T : Set Site) : Prop := ∃ J : Site ↪ Site, ∀ s, J s ∉ T

theorem HasRoom.exists_range : HasRoom T → ∃ J : Site ↪ Site, .range J = Tᶜ := fun ⟨J, h⟩ =>
  let ⟨e⟩ := (J.codRestrict Tᶜ h).antisymm (.subtype _); ⟨e.toEmbedding.trans (.subtype _), (e.surjective.range_comp _).trans Subtype.range_coe⟩

theorem HasRoom.image (E : Site ↪ Site) : HasRoom T → HasRoom (E '' T) | ⟨J, h⟩ => ⟨J.trans E, by simpa⟩

theorem HasRoom.corner [Consts k Φ] [Serves k Φ] (room : HasRoom T) (ρ : Φ →+* Module.End R N) {Z : Submodule R N} (full : ∀ c, Lies Tᶜ c → ∀ ξ ∈ Z, ρ (emb k Φ c) ξ ∈ Z) :
    (∀ c, Lies Tᶜ c → G (Z.map (ρ (emb k Φ c))) ⊥ ≤ .ofReal ‖c‖ * G Z ⊥) ∧ (G Z ⊥ ≠ ∞ → ∀ φ, Lies Tᶜ φ → .ofReal ‖φ‖ * G Z ⊥ ≤ G (Z.map (ρ φ)) ⊥) := by
  obtain ⟨J, eq⟩ := room.exists_range
  have key (fin) := gauge_corner (G := G) ((ρ.comp (emb k Φ).toRingHom).comp (moveHom J)) (B := ⊥) (fun c => full _ ((lies_move J (OpField.lies c)).mono (by simp [eq]))) (by simp) fin
  refine ⟨fun c off => ?_, fun fin φ off => ?_⟩
  · obtain rfl | ne := eq_or_ne c 0; · simp
    by_cases fin : G Z ⊥ = ∞; · simp [fin, ne]
    obtain ⟨c, rfl⟩ := Diagonal.True.exists_eq_move (eq ▸ off)
    exact (key fin c).trans_le (by rw [← Grand.Variety.norm_hom (moveHom J) c]; rfl)
  obtain ⟨φ, rfl⟩ := Diagonal.True.exists_eq_move (eq ▸ off)
  obtain ⟨c, l, unit⟩ := Grand.Variety.exists_isUnit_add k φ
  have := (G.map_eq ((Module.End.isUnit_iff _).1 ((unit.map (moveHom J)).map ρ)).1 Z ⊥).ge
  rw [Submodule.map_bot, map_add, map_add, QuaternionForms.moveHom_apply J (emb k Φ c), ← Diagonal.True.hom_move] at this
  replace := this.trans ((G.mono_left (map_add_le ..)).trans ((G.sup_le_add ..).trans (add_le_add le_rfl (key fin c).le)))
  refine (ENNReal.add_le_add_iff_right (by finiteness)).1 (le_trans ?_ this)
  rw [← add_mul, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith [show ‖move J φ‖ = _ from Grand.Variety.norm_hom (moveHom J) φ]))

theorem Whole.Rk_times_off [Consts k 𝔽] {S : Whole k 𝔽} {O} (on : ∀ u ∈ O, S.CommutesOff ∅ u) (room : HasRoom T) (D) :
    Rk (S.times O (X.self.secs D)) ⊥ = Rk (S.times O {s ∈ X.self.secs D | Lies Tᶜ s}) ⊥ := by
  refine le_antisymm ?_ (Rk.mono_left (span_mono (Set.image2_subset_right fun _ => And.left)))
  rw [Whole.times, ← Set.iUnion_image_left, span_iUnion₂]
  refine Diagonal.Seeds.gauge_biSup_le _ fun A sub fin => ?_
  obtain ⟨J, room⟩ := room
  obtain ⟨g, eq⟩ := Grand.Variety.exists_move_on J fin.countable
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (fin.countable.image S.x)
  obtain ⟨θ, unit, -, conj⟩ := S.serves.out g ∅ x Set.countable_empty nofun
  rw [← Rk.map_eq ((Module.End.isUnit_iff _).1 ((unit.map (emb S.Φ S.E)).map S.ρ)).1, Submodule.map_bot]
  refine Rk.mono_left (map_le_iff_le_comap.2 (iSup₂_le fun s m => span_le.2 (Set.image_subset_iff.2 fun u i => mem_comap.2 (Set.mem_of_eq_of_mem ?_
    (smul_mem _ (op (moveHom S.sites θ)) (subset_span ⟨_, ⟨Model.Over.move_mem_sections_of_mem J (sub m), (lies_move J (OpField.lies s)).mono (Set.image_subset_iff.2 fun s _ => room s)⟩, u, i, rfl⟩))))))
  obtain ⟨n, e⟩ := all ⟨s, m, rfl⟩
  have key : emb S.Φ S.E θ * S.x s = g • S.x s * emb S.Φ S.E θ := by simpa only [e] using! conj n
  dsimp only
  rw [← map_smul, ← on u i θ (by simpa using OpField.lies θ), eq s m, ← Module.End.mul_apply, ← map_mul, key]; simp
end Robustness.Bridge

namespace Diagonal.Pairing.IsPlain
variable {S : Pairing X} [Consts k S.Φ] [Serves k S.Φ] {V : Set S.U} (h : S.IsPlain k V) (room : HasRoom T) {A : Set X.self.Fn} (off : ∀ a ∈ A, Lies Tᶜ a)
include h room off

omit [Serves k S.Φ] in
theorem exists_turn_off {L} (sub : L ⊆ S.part A V) (fin : L.Finite) {α : Type} [Finite α] (φ : α → S.Φ) : ∃ γ : Sym, (∀ a, Lies (even.trans even '' T)ᶜ (spare (spare γ) • φ a)) ∧
    ∀ g ∈ ({γ, γ⁻¹} : Set _), ∃ τ : S.U →+ S.U, (∀ (φ : S.Φ) u, τ (op φ • u) = op (spare (spare g) • φ) • τ u) ∧ ∀ v ∈ L, τ v = v := by
  have := fin.fintype
  choose a ma v mv eq using fun u : L => sub u.2
  obtain ⟨F, out, cF, fix⟩ := lies_pi.2 fun u => off _ (ma u)
  obtain ⟨W, -, cW, lies⟩ := (Nominal.lies φ).exists_countable
  obtain ⟨J, room⟩ := room
  obtain ⟨γ, still, into⟩ := GaussianFoundations.Limit.exists_into cF (cW.preimage (even.trans even).injective) (infinite_diff J cF)
  refine ⟨γ, fun a => QuaternionForms.lies_smul_iff.2 ((lies.apply a).mono fun s m ⟨t, i, e⟩ => ?_), fun g m => (h.turn g).imp fun τ ⟨x, y, z⟩ => ⟨y, fun u i => ?_⟩⟩
  · obtain rfl : even (even (γ.symm t)) = s := (spare (spare γ)).injective (by simpa using e)
    obtain ⟨-, k⟩ | ⟨r, rfl⟩ := into ⟨_, m, γ.apply_symm_apply t⟩
    exacts [out k i, room r i]
  have : g • a = a := m.elim (· ▸ fix γ still) fun (e : _ = _) => e ▸ inv_smul_eq_iff.2 (fix γ still).symm
  rw [← show _ = u from eq ⟨u, i⟩, x, z _ (mv _), ← map_smul]; exact congrArg (S.x · • _) (congrFun this _)

variable [Module S.Φ N] [SMulCommClass S.Φ R N] {Z Z' : Submodule R N} {M : Type} [AddCommGroup M] [Module R M] (mul : S.U →+ N →ₗ[R] M)

theorem le_prod (eval : ∀ ψ : S.U →ₗ[S.Φᵐᵒᵖ] S.Φ, ∃ val : M →ₗ[R] N, ∀ u ξ, val (mul u ξ) = ψ u • ξ)
    (full : ∀ c : k, Lies (even.trans even '' T)ᶜ c → ∀ ξ ∈ Z, emb k S.Φ c • ξ ∈ Z) (fin : G Z ⊥ ≠ ∞) :
    Rk (span S.Φᵐᵒᵖ (S.part A V)) ⊥ * G Z ⊥ ≤ G (⨆ u ∈ S.part A V, Z.map (mul u)) ⊥ := by
  obtain zero | ne := eq_or_ne (G Z ⊥) 0; · simp [zero]
  rw [← ENNReal.le_div_iff_mul_le (.inl ne) (.inl fin), span_eq_iSup_of_singleton_spans]
  refine Seeds.gauge_biSup_le _ fun L sub f => (ENNReal.le_div_iff_mul_le (.inl ne) (.inl fin)).2 (le_trans ?_ (G.mono_left (biSup_mono sub)))
  induction L, f using Set.Finite.induction_on with
  | empty => simp
  | @insert v L _ f ih =>
    rw [iSup_insert, iSup_insert, sup_comm, sup_comm (map ..), Rk.sup_left, G.sup_left, add_mul, sup_bot_eq, sup_bot_eq]
    obtain ⟨π, ker, big⟩ := Seeds.exists_functional v (⨆ u ∈ L, S.Φᵐᵒᵖ ∙ u)
    obtain ⟨γ, lies, turn⟩ := h.exists_turn_off room off sub (f.insert v) fun _ : Unit => π v
    obtain ⟨τ, a, b⟩ := turn γ⁻¹ (by simp)
    let ψ : S.U →ₗ[S.Φᵐᵒᵖ] S.Φ := ⟨⟨fun u => spare (spare γ) • π (τ u), by simp⟩, by simp [a]⟩
    obtain ⟨val, spec⟩ := eval ψ
    have eq {u} (m : u ∈ insert v L) (ξ) : val (mul u ξ) = (spare (spare γ) • π u) • ξ := (spec u ξ).trans (congrArg (fun u => (spare (spare γ) • π u) • ξ) (b u m))
    refine add_le_add (ih (Set.insert_subset_iff.1 sub).2) (le_trans (mul_le_mul_left (by rwa [rank_smul]) _) ((((room.image _).corner G (Module.toModuleEnd R N) full).2 fin _ (lies ())).trans
      (le_trans (G.mono ?_ (map_le_iff_le_comap.2 (iSup₂_le fun u m => ?_))) (G.map_le val ..)))) <;> rintro _ ⟨ξ, i, rfl⟩
    exacts [⟨_, ⟨ξ, i, rfl⟩, eq (.inl rfl) ξ⟩, (eq (.inr m) ξ).trans (by simp [show π u = 0 from ker (le_biSup (S.Φᵐᵒᵖ ∙ ·) m (mem_span_singleton_self u))])]

theorem prod_le_of_bases {W D ε} (bases : S.HasBases k W D ε) (copy : ∀ g : Sym, ∀ φ ∈ W, g • φ ∈ W) (mem : A ⊆ secs X D) 
    (smul : ∀ (φ : S.Φ) u ξ, mul (op φ • u) ξ = mul u (φ • ξ))
    (full : ∀ c : k, Lies (even.trans even '' T)ᶜ c → ∀ ξ ∈ Z', emb k S.Φ c • ξ ∈ Z') (le : ∀ φ ∈ W, Lies (even.trans even '' T)ᶜ φ → ∀ ξ ∈ Z, φ • ξ ∈ Z') :
    G (⨆ u ∈ S.part A V, Z.map (mul u)) ⊥ ≤ (Rk (span S.Φᵐᵒᵖ (S.part A V)) ⊥ + .ofReal ε) * G Z' ⊥ := Seeds.gauge_biSup_le _ fun L sub f => by
  have := f.fintype
  obtain ⟨n, u, e, size, basis⟩ := bases L (sub.trans (Set.image2_subset mem h.subset_seed)) f
  choose c wide eq using fun v : L => basis v v.2
  obtain ⟨γ, lies, turn⟩ := h.exists_turn_off room off sub f (Sum.elim (emb k S.Φ <| e ·) c.uncurry)
  obtain ⟨τ, a, b⟩ := turn γ (by simp)
  generalize spare (spare γ) = g at *
  refine (G.mono_left (X' := ⨆ j, (Z'.map (Module.toModuleEnd R N (emb k S.Φ (g • e j)))).map (mul (τ (u j)))) (iSup₂_le fun v m => ?_)).trans ((G.iSup_le_sum ..).trans
    ((Finset.sum_le_sum fun j _ => le_trans (by simpa only [Submodule.map_bot] using G.map_le (mul (τ (u j))) _ ⊥) (((room.image _).corner G (Module.toModuleEnd R N) full).1 (g • e j)
      ((emb k S.Φ).lies_iff.1 (by simpa using lies (.inl j))))).trans ?_))
  · rintro _ ⟨ξ, i, rfl⟩
    rw [← b v m, show v = _ from eq ⟨v, m⟩, map_sum, map_sum, LinearMap.sum_apply]
    exact sum_mem_iSup fun j => ⟨_, ⟨_, le _ (copy g _ (wide ⟨v, m⟩ j)) (lies (.inr (⟨v, m⟩, j))) ξ i, rfl⟩, by rw [a, smul]; simp [mul_smul]⟩
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (by simp)]
  exact mul_le_mul_left (le_trans (by simp) (size.trans (add_le_add (Rk.mono_left (span_mono sub)) le_rfl))) _
end Diagonal.Pairing.IsPlain

namespace Robustness.Bridge
variable (K k) [Consts K X.self.Fn] (S : Diagonal.Pairing X) [Consts k S.Φ]

structure Lifted where
  (k₀ E : Type)
  [ground : OpField k₀]
  [field : OpField E]
  [algebra : Algebra ℚ S.Φ]
  [consts : Consts S.Φ E]
  [serves : Serves S.Φ E]
  ρ : E →+* Module.End S.Φᵐᵒᵖ S.U
  x : 𝔽 →ₒ E
  small : k₀ →ₒ K
  x_emb (c) : x (emb K 𝔽 c) = emb S.Φ E (S.ι (emb K 𝔽 c))
  swaps : ((S.ι.comp (emb K 𝔽)).comp small).toNHom.Serves
  const (c) : S.ι (emb K 𝔽 (small c)) ∈ Set.range (emb k S.Φ)
  eq (s u) : ρ (x s) u = S.x s • u
  gens : Set S.U
  plain : S.IsPlain k gens
  emb_smul (c) : ∀ u ∈ gens, ρ (emb S.Φ E c) u = op (move (even.trans even) c) • u
  reach : Set 𝔽 → Prop := fun _ => True

attribute [instance] Lifted.ground Lifted.field Lifted.consts Lifted.serves

variable {K k S} in
abbrev Lifted.whole (L : Lifted K k S) : Whole K 𝔽 :=
  { L with k := L.k₀, Φ := S.Φ, U := S.U, j := S.ι.comp (emb K 𝔽), sites := even.trans even, room := Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩, J := even }

variable {K k S} in
theorem Lifted.odd (L : Lifted K k S) : ∀ u ∈ L.gens, L.whole.CommutesOff ∅ u := fun u m c _ => L.emb_smul c u m

variable {K k S} (R N) in
abbrev Lifted.times (L : Lifted K k S) [Module S.Φ N] [SMulCommClass S.Φ R N] : Times L.whole R N (S.product R N).A :=
  ⟨Module.toModuleEnd R (S := S.Φ) N, (Module.toModuleEnd R _).comp S.x.toRingHom, (S.product R N).mul, fun _ _ _ => L.eq .. ▸ (S.product R N).smul_mul .., (S.product R N).mul_smul⟩

end FormsAsCovers.Summit.Robustness.Bridge
