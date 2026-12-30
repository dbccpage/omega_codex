import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.BaseScalarTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.BaseSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThinDiagonals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.VariableExchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GenericAtlasGradingVariables
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Ultraproducts

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open FormsAsCovers.Graph
open Diagonal.True (field field_le isSub_field subset_field old new const_compatibility exists_subfield swaps_range)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝓐 𝓐' : Set X.F}

theorem nearby_of_sections {n} {N : ℕ → Set X.F} {u : ℕ → X.F} (h : Tendsto N late ((X.chart n).variety.sections 0)) (m : ∀ j, u j ∈ N j) :
    Tendsto (X.self.embed <| u ·) late (X.self.nearby 0) := fun _ v =>
  (h.eventually (Transport.eventually_ground (Y := X.self) (n := n) (Q := 0) .zero v (.refl _))).mono fun j h => h _ (Submodule.subset_span ⟨_, m j, Transport.move_id _⟩)

abbrev HomogeneouslyGeneratedBase.mono (U : HomogeneouslyGeneratedBase X 𝓐) (l : 𝓐' ⊆ 𝓐) : HomogeneouslyGeneratedBase X 𝓐' := { U with le := l.trans U.le }

set_option maxHeartbeats 800000 in
theorem HomogeneouslyGeneratedBase.line (U : HomogeneouslyGeneratedBase X 𝓐) : ∃ V : HomogeneouslyGeneratedBase X.line (field (old X '' 𝓐 ∪ .range (new X))),
    Set.range V.ι = field (old X '' .range U.ι ∪ .range (new X)) ∧ ∀ f, U.Has f 0 → V.Has (old X f) 0 := by
  let R := Line.rational X.k X.F ℚ
  have const : .range (emb X.line.k X.line.F) ⊆ (field (old X '' .range U.ι ∪ .range (new X)) : Set X.line.F) :=
    Set.range_subset_iff.2 fun a => subset_field _ (.inl ⟨_, U.consts a, const_compatibility X a⟩)
  obtain ⟨F, _, ι, eq⟩ := exists_subfield _ (swaps_range X.line.k X.line.F) const <| by
    rintro g _ (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
    exacts [.inl ⟨_, ⟨g • a, rfl⟩, by simp only [map_smul]⟩, .inr ⟨q, (R.fixed ..).symm⟩]
  have mem {a} (m : a ∈ Set.range U.ι) : old X a ∈ Set.range ι := eq.ge (subset_field _ (.inl ⟨a, m, rfl⟩))
  have fix (J q) : QuaternionForms.move J (new X q) = new X q := (exists_move_eq J _).elim fun g e => e.trans (R.fixed g q)
  let Has g w := ∃ q f, U.Has f w ∧ new X q * old X f = g
  have has {f w} (h : U.Has f w) : Has (old X f) w := ⟨0, f, h, by rw [show new X 0 = 1 from R.x.map_zero_eq_one, one_mul]⟩
  have copy (J) {g w} : Has g w → Has (QuaternionForms.move J g) w := by
    rintro ⟨q, f, h, rfl⟩
    exact ⟨q, _, U.copy J h, ((map_mul (moveHom J) (new X q) (old X f)).trans (congrArg₂ _ (fix J q) (Transport.hom_move ..).symm)).symm⟩
  refine ⟨⟨⟨U.E, Has, fun n => (U.exp n).comp (.fst (X.E n) ℚ), fun c => const_compatibility X c ▸ has (U.const c), fun n ψ => ⟨ψ.2, _, U.scalar n ψ.1, rfl⟩,
    fun n => (U.bases n).mono fun _ h => Set.forall_mem_image.2 fun b m => (h b m).imp fun _ => has, fun {G} _ (j : R.G →ₒ G) t fix free => ?_⟩, F, ι, fun c => eq.ge (const ⟨c, rfl⟩),
    fun φ j => old X (U.unit φ j), fun φ j => (U.isUnit φ j).map _, fun φ => (X.toLine.tendsto_nearby Transport.convex_zero).comp (tendsto_comap_iff.2
      ((Diagonal.Seeds.tendsto_singleton Transport.convex_zero).comp (tendsto_comap_iff.2 (U.narrow φ)))), fun φ j => map_mul (old X) .. ▸ mem (U.pair φ j),
    copy, field_le (isSub_field _) ?_⟩, eq, fun _ => has⟩
  · obtain ⟨T⟩ : Nonempty (Line.Rational X.k X.F U.E) := inferInstance
    obtain ⟨Δ, h⟩ := U.lift (emb X.F T.G) T.x T.fixed T.independent
    obtain ⟨φ, ψ, a, b, c, e⟩ := R.exists_extend T (.same Δ fun a => (h (U.const a)).trans (.trans (by simp) (T.const a))) j t fix free
    replace c s : ψ (emb X.F _ s) = φ (Δ s) := c s
    exact ⟨ψ, fun _ w ⟨q, f, k, l⟩ => l ▸ show ψ (R.x q * emb X.F R.G f) = j (R.x q * emb X.F R.G f) * t w by simp [c, e, h k, a, b, mul_assoc]⟩
  rintro _ (⟨f, m, rfl⟩ | ⟨q, rfl⟩)
  · refine Subring.mem_comap.1 (field_le ((isSub_field _).comap (old X).toRingHom) ?_ (U.le m))
    exact fun f ⟨w, h, k⟩ => Subring.mem_comap.2 (subset_field _ ⟨w, has h, fun φ j => by simpa only [map_mul, map_ev, map_oddEmbedding] using! mem (k φ j)⟩)
  refine subset_field _ ⟨0, ⟨q, 1, map_one (emb X.k X.F) ▸ U.const 1, by rw [map_one, mul_one]⟩, fun φ j => eq.ge (mul_mem (subset_field _ (.inr ⟨q, (fix ..).symm⟩)) (eq.le ?_))⟩
  obtain ⟨x, e⟩ := mem (U.pair φ j)
  exact ⟨od (od x), by rw [map_oddEmbedding, map_oddEmbedding, e, zero_add, map_mul (old X)]⟩

theorem eventually_descends {Ω L : Type} [OpField Ω] [OpField L] [Consts Ω X.F] [Consts L X.F] {D} {ε : ℝ} (c : IsConvex D) (z : 0 ≤ D) (p : 0 < ε)
    (descends : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ N in X.systems D, ∀ g ∈ N, ∀ Λ > 0, excess Ω Λ N (ideal Ω g) ≤ excess L Λ N (ideal L g) + ε) :
    ∀ᶠ f in nearIn (.range (emb L X.F)) D, ∃ a ∈ Set.range (emb Ω X.F), ‖f - a‖ ≤ ε := by
  have one {f : X.F → X.F} (h : Tendsto (X.self.embed <| f ·) (nearIn (.range (emb L X.F)) D) (X.self.nearby D)) := (Diagonal.Seeds.tendsto_singleton c).comp (tendsto_comap_iff.2 h)
  have lim := Model.systems_union (one (f := 0) (by simpa using nearby_sec (Y := X.self) (s := 0) (.of_forall fun _ => zero_mem _))) (Model.systems_union
    (one (f := 1) (by simpa using nearby_sec (Y := X.self) (s := 1) (.of_forall fun _ => X.self.all.one z))) (one (f := id) (tendsto_comap.mono_left inf_le_left)))
  filter_upwards [lim.eventually (descends (show 0 < ε / 8 by positivity)), mem_inf_of_right (mem_principal_self _)] with f h ⟨a, e⟩
  have half : excess L 2 ({0} ∪ ({1} ∪ {f})) (ideal L (0 : X.F)) ≤ 1 / 2 + ‖(0 : X.F)‖ := Variety.excess_le (by simp) <| by
    refine (Rk.mono (X' := (LinearMap.toSpanSingleton Lᵐᵒᵖ X.F 1).range) (Submodule.span_le.2 ?_) bot_le).trans (le_self_add.trans ((Rk.range_add_ker _).trans_le ?_))
    · rintro _ (rfl | rfl | rfl); exacts [zero_mem _, ⟨1, by simp⟩, ⟨op a, by simpa⟩]
    rw [← Rk.congr (opLinearEquiv Lᵐᵒᵖ (M := L))]; simp
  obtain ⟨y, r, r0, le, lt⟩ := exists_of_excess_lt ((h 0 (.inl rfl) 2 two_pos).trans_lt (add_lt_add_of_le_of_lt half (show ε / 8 < ε / 4 by linarith)))
  replace le := (Rk.sup_left (Ωᵐᵒᵖ ∙ 1) (Ωᵐᵒᵖ ∙ f) (ideal Ω y)).ge.trans ((Rk.mono (sup_le (Submodule.span_mono (by simp)) (Submodule.span_mono (by simp))) (by simp)).trans le)
  have fin := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le)
  replace le := (ENNReal.toReal_add fin.1 fin.2).ge.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) le)
  obtain ⟨u, dvd, x⟩ := FormsAsCovers.Tests.Sec.exists_idem (1 : X.F) (ideal Ω y) (div_pos p four_pos)
  obtain ⟨v, mem, z⟩ := FormsAsCovers.Tests.Sec.exists_idem f (Ωᵐᵒᵖ ∙ 1 ⊔ ideal Ω y) (div_pos p four_pos)
  obtain ⟨_, m, t, k, e⟩ := Submodule.mem_sup.1 mem
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 m
  replace dvd : ‖u‖ ≤ ‖y‖ := by simpa using norm_le_of_dvd dvd
  refine ⟨_, ⟨b.unop, rfl⟩, ?_⟩
  rw [show f - emb Ω X.F b.unop = f * emb Ω X.F (1 - v) + t by rw [eq_sub_of_add_eq' e]; simp [mul_sub]]
  grw [norm_add_le, rank_mul_le_right, norm_le_of_dvd k, show ‖emb Ω X.F (1 - v)‖ = _ from norm_hom (emb Ω X.F).toRingHom _]
  linarith [norm_zero (E := X.F), norm_sub_norm_le 1 u, show ‖(1 : Ω)‖ = 1 by simp]

theorem eventually_small (B : Diagonal.Fibration X) {D} {ε : ℝ} (c : IsConvex D) (z : 0 ≤ D) (p : 0 < ε) :
    ∀ᶠ f in nearIn (.range (emb B.L X.F)) D, ∃ a ∈ Set.range (emb B.Ω X.F), ‖f - a‖ ≤ ε := eventually_descends c z p (B.descends c)

theorem alike_near {Y : X.Over} {H} {p Q Z : Deg H} {J 𝓣 𝓑 ε} {M : Bool → Y.Mod H} {R} (close : ∀ {D} {ε : ℝ}, IsConvex D → 0 ≤ D → 0 < ε → ∀ᶠ f in nearIn 𝓐' D, ∃ a ∈ 𝓐, ‖f - a‖ ≤ ε)
    (cp : Cvx p) (cZ : Cvx Z) (z : 0 ≤ Z.1)
    (h : Alike p Q Z (fun e => nearIn 𝓐 (e • Z.1)) J 𝓣 𝓑 ε M R) : Alike p Q Z (fun e => nearIn 𝓐' (e • Z.1)) J 𝓣 𝓑 ε M R :=
  ⟨h.graph, fun t x b y b' y' l δ pos => by
    obtain ⟨θ, pos, h⟩ := h.base t x b y b' y' l δ pos
    have c := cZ.smul (sub_nonneg.2 l)
    let l' := (nearIn 𝓐' ((b' - b) • Z.1)).comap Prod.fst ⊓ comap (fun x : X.F × X.F => ‖x.1 - x.2‖) (𝓝 0)
    have lim : Tendsto Prod.snd l' (comap X.self.embed (X.self.nearby ((b' - b) • Z.1))) := tendsto_comap_iff.2 (nearby_congr (a := fun x : X.F × X.F => X.self.embed x.1) (b := (X.self.embed ·.2))
      ((tendsto_comap.mono_left inf_le_left).comp (tendsto_comap.mono_left inf_le_left)) ((tendsto_comap.mono_left inf_le_right).congr (by simp [← map_sub])))
    obtain ⟨_, ⟨U, u, sub⟩, V, v, e⟩ := mem_inf_iff_superset.1 (lim.eventually (eventually_inf_principal.1 h))
    obtain ⟨η, η0, small⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 v
    refine ⟨_, half_pos pos, ((close c (smul_nonneg (sub_nonneg.2 l) z) (lt_min η0 (half_pos pos))).and u).mono fun f ⟨⟨a, m, near⟩, i⟩ _ σ q r => ?_⟩
    rw [le_min_iff] at near
    refine @e (f, a) ⟨sub i, small (by simpa using near.1)⟩ m _ _ _ { ratio_mono r cp (half_le_self pos.le) with near := ?_ }
    rw [show Transport.ground Y (QuaternionForms.move J a) * Y.fn σ - Y.fn q = Transport.ground Y (QuaternionForms.move J f) * Y.fn σ - Y.fn q -
      ((Transport.ground Y).toRingHom.comp (moveHom J)) (f - a) * Y.fn σ by rw [map_sub, sub_mul]; exact (sub_sub_sub_cancel_left ..).symm]
    exact (norm_sub_le ..).trans ((add_le_add r.near ((rank_mul_le_left ..).trans ((norm_hom ..).trans_le near.2))).trans (add_halves θ).le)⟩

theorem alike_large {Y : X.Over} {H} {p Q Z : Deg H} {J 𝓣 𝓑 ε} {M : Bool → Y.Mod H} {R} (B : Diagonal.Fibration X) (cp : Cvx p) (cZ : Cvx Z) (z : 0 ≤ Z.1)
    (h : Alike p Q Z (fun e => nearIn (.range (emb B.Ω X.F)) (e • Z.1)) J 𝓣 𝓑 ε M R) : Alike p Q Z (fun e => nearIn (.range (emb B.L X.F)) (e • Z.1)) J 𝓣 𝓑 ε M R :=
  alike_near (eventually_small B) cp cZ z h

end

set_option maxHeartbeats 800000 in
theorem eventually_uncovers {P : Type} {d e : ℕ} [NeZero e] [Meets d P] {W : Counted P} {W₀ : Source e} (V : Submodule ℚ W₀.E) [Countable V] (f : W₀.Hom W.toSource)
    {w : W.E →ₗ[ℚ] V} (back : ∀ ψ : V, w (f.exp ψ) = ψ) : letI ι := (emb (Op W.Ω) W.F).comp (OpHom.ofFEmb f.emb)
    ∀ᶠ A : W.Atlas in W.models, ∃ U : HomogeneouslyGeneratedBase A.model (.range ι ∪ .range fun ψ : V => W.x (f.exp ψ)),
      Set.range U.ι = .range ι ∧ (∀ a, U.Has (emb (Op W.Ω) W.F a) 0) ∧ ∀ ψ, w ψ = 0 → U.Has (W.x ψ) 0 := by
  filter_upwards [eventually_countable_forall.2 fun ψ : V => W.eventually_mem (f.exp ψ),
    W.eventually_narrows (Set.countable_range fun x : V × ℕ => f.term '' {W₀.quotient x.2 x.1})] with A mem narrows
  let ι := (emb (Op W.Ω) W.F).comp (OpHom.ofFEmb f.emb)
  let Has (g : W.F) φ := ∃ p : W.Term, Powers.term W.x p = g ∧ w p.1 = φ
  have has (a) : Has (emb (Op W.Ω) W.F a) 0 := ⟨(0, a), by simp [Powers.term], map_zero w⟩
  have cen (ψ s) : Commute (W.x ψ) s := (Apart.of_fixed (W.scalars.scalar · ψ)).commute
  have fix (J ψ) : moveHom J (W.x ψ) = W.x ψ := (exists_move_eq J _).elim fun g e => e.trans (W.scalars.scalar g ψ)
  have copy (J) {g v} : Has g v → Has (QuaternionForms.move J g) v := by
    rintro ⟨p, rfl, k⟩
    exact ⟨(p.1, QuaternionForms.move J p.2), ((map_mul (moveHom J) (W.x p.1) (emb _ _ p.2)).trans (congrArg₂ _ (fix ..) (Transport.hom_move ..).symm)).symm, k⟩
  let u (φ : V) j := W.x (f.exp (-φ)) * ι (W₀.𝓚.unit φ j)
  have pair (ψ φ : V) (j) : W.x (f.exp ψ) * (u (ψ + φ) j * u (-φ) j) ∈ Set.range ι := ⟨W₀.𝓚.unit ↑(ψ + φ) j * W₀.𝓚.unit ↑(-φ) j, by
    simp only [u]; rw [(cen ..).symm.mul_mul_mul_comm, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; simp⟩
  have gen (ψ : V) (a) : W.x (f.exp ψ) * ι a ∈ field {g | ∃ v, Has g v ∧ ∀ φ j, ev g * od (od (u (v + φ) j * u (-φ) j)) ∈ Set.range ι} :=
    subset_field _ ⟨ψ, ⟨(_, _), rfl, back ψ⟩, fun φ j => let ⟨x, e⟩ := pair ψ φ j; ⟨ev a * od (od x), by
      rw [map_mul ι, map_ev, map_oddEmbedding, map_oddEmbedding, e, map_mul od, map_mul od, map_mul Variety.ev, show od (W.x _) = _ from fix .., show od (W.x _) = _ from fix .., show ev (W.x _) = _ from fix ..,
        (cen ..).symm.left_comm]; exact (mul_assoc ..).symm⟩⟩
  refine ⟨⟨⟨V, Has, fun n => (w ∘ₗ (A.piece n).V.subtype).toAddMonoidHom, fun c => W.scalars.adjoins.tower c ▸ has _,
    fun n ψ => ⟨(ψ.1, 1), .trans (by simp [Powers.term]) ((A.piece n).x ψ).symm, rfl⟩,
    fun n => ((A.piece n).exists_terms.choose_spec 1 one_pos).mono fun i k b m => let ⟨p, _, e⟩ := k.2 b m; ⟨_, _, e, rfl⟩, fun j t fixed free => ?_⟩, _, ι,
    f.onto.forall.2 fun c => ⟨emb W₀.K _ c, (f.change_emb _).symm.trans ((congrArg _ (W₀.scalars.adjoins.tower c)).trans (f.change.const c))⟩, u,
    fun φ j => (W.x.val_isUnit _).mul ((Pi.isUnit_iff.1 (FormsAsCovers.Powers.Vol.Agree.isUnit (W₀.𝓚.mono_unit W₀.𝓢 φ.1)) j).map _), fun φ => ?_, fun φ j => by simpa using pair 0 φ j,
    copy,
    ?_⟩, rfl, has, fun ψ z => ⟨(ψ, 1), by simp [Powers.term], z⟩⟩
  · have comm (φ s) : Commute (t φ) s := (Apart.of_fixed (fixed · φ)).commute
    have both := Transport.independent_prod (FormsAsCovers.Cover.Model.isFree_iff.1 W.scalars.adjoins.free) free cen comm
    obtain ⟨Δ, old, new⟩ := W.scalars.lift (j := j.comp (emb _ _)) (y := ⟨fun ψ => t (w ψ) * j (W.x ψ), by simp,
        fun _ _ => by simp only [map_add, AddChar.map_add_eq_mul, map_mul]; exact (comm ..).mul_mul_mul_comm ..⟩)
      (fun g ψ => show g • (t (w ψ) * j (W.x ψ)) = t (w ψ) * j (W.x ψ) by rw [smul_mul', fixed, ← map_smul j, W.scalars.scalar])
      fun _ _ e inj => both (e := fun k => (w (e k), e k)) fun _ _ h => inj (congrArg Prod.snd h)
    exact ⟨Δ, fun _ _ ⟨p, a, b⟩ => by rw [← a, ← b, ← comm, Powers.term, map_mul, map_mul, old, new]; exact mul_assoc ..⟩
  · obtain ⟨n, mem⟩ := (mem (-φ)).exists
    have lim := Source.Piece.Narrows.tendsto (A := A.piece n) (t := fun j => f.term '' {W₀.quotient j φ})
      (fun ε z => (narrows n ε z).imp fun _ => .imp_right fun h _ ⟨j, e⟩ => h _ ⟨(φ, j), e⟩) (fun _ => Set.forall_mem_image.2 fun _ e => e ▸ mem)
      fun δ z => let ⟨η, p, h⟩ := f.exists_thin z; (W₀.eventually_quotients (ℚ ∙ φ.1) (Set.finite_singleton ⟨_, Submodule.mem_span_singleton_self _⟩) p).mono fun _ k => h _ (by simpa using k)
    exact nearby_of_sections (X := A.model) (n := n) lim fun j => ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩)
  · simpa only [ZeroMemClass.coe_zero, map_zero, AddChar.map_zero_eq_one, one_mul] using! gen 0 a
  simpa only [map_one, mul_one] using! gen ψ 1

end FormsAsCovers.Summit.Robustness.Covers
