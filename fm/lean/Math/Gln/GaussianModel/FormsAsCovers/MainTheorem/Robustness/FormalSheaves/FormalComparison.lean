import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ComparisonScaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LinkedQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalModuleIdentification

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R₂ Λ ι K : Type} [OpField R₂] [Ring Λ] [Fintype ι] [DecidableEq ι] {k n d : ℕ} {G : Gauge Λ} [OpField K] [NeZero d] {X : Polarised K Unit d} {J : Joint X.Lim Λ k}
  {μ : ScaledLengthModel X} {a T : ℚ} {θ : X.Lim}

set_option maxHeartbeats 800000

theorem link_inside {f : Formula X.Lim} {Rel δ} (scalar : od θ = ev θ) (mem : θ ∈ μ.𝓡.sec a) (rows : ∀ j, ∀ x ∈ givenRows (J.side j), x.In μ.𝓡) (o : f.Over μ.𝓡 T)
    (h : ∀ p ∈ ({⟨T, f.tgt, f.L⟩, ⟨f.src, f.tgt, f.E⟩, ⟨f.tgt, f.tgt + a, θ⟩} : Set _),
      Linked G (fun a b s => entrywise Unit (J.side true) (μ.π a b (ev s))) (fun j => spans (J.side true) μ.π (givenRows (J.side j))) Rel δ p) (j) :
    let I := (Rel T).map (entrywise Unit (J.side true) (μ.π T (T + a) (od θ))); let N j := inside (J.side j) a θ μ.π
    G ((N j).top T) (I ⊔ (N j).bot T) ≤ δ ∧ G (I ⊓ f.val (N j) T) (f.val (N !j) T) ≤ 5 * δ := by
  intro I N
  let φ := entrywise Unit (J.side true)
  have rep := μ.is.isRep
  have mθ (t) : θ ∈ μ.𝓡.sec (t + a - t) := by rwa [add_sub_cancel_left]
  have one {t t' s} (m : s ∈ μ.𝓡.sec (t' - t)) : φ (μ.π t t' (ev s)) * φ (μ.π t t (ev 1)) = φ (μ.π t t' (ev s)) := by rw [← map_mul, map_one, rep.mul_one (s := ev s) (μ.full.move even m)]
  have stable (j) {t t' s} (m : s ∈ μ.𝓡.sec (t' - t)) := μ.stable (M := J.side true) (rows j) m
  constructor
  · refine le_trans (G.mono ?_ ?_) ((G.map_le (φ (μ.π T (T + a) (od θ))) ..).trans ((h _ (.inl rfl)).total j))
    · rintro _ ⟨ξ, -, rfl⟩; exact ⟨_, ⟨ξ, rfl⟩, by rw [scalar]; exact LinearMap.congr_fun (one (mθ T)) ξ⟩
    exact (Submodule.map_sup ..).trans_le (sup_le_sup_left (by rw [scalar]; exact Submodule.map_le_iff_le_comap.2 (stable j (mθ T))) _)
  have comm {t s} (m : s ∈ μ.𝓡.sec (f.tgt - t)) :
      φ (μ.π f.tgt (f.tgt + a) (ev θ)) * φ (μ.π t f.tgt (ev s)) = φ (μ.π (t + a) (f.tgt + a) (ev s)) ∘ₗ φ (μ.π t (t + a) (od θ)) := by
    have x (t) : od θ ∈ _ := μ.full.move odd (mθ t)
    have y : ev s ∈ _ := μ.full.move even m
    rw [← Module.End.mul_eq_comp, ← map_mul, ← map_mul, ← scalar, ← rep.mul (x _) y, ← rep.mul (by rwa [add_sub_add_right_eq_sub]) (x _), (Grand.Variety.commute_evenEmbedding_oddEmbedding ..).eq]
  have key := (h _ (.inl rfl)).formula (h _ (.inr (.inl rfl))) (h _ (.inr (.inr rfl))) (one o.2) (stable · o.2) (stable · (mθ _)) j
  rw [comm o.1, comm o.2, LinearMap.range_comp, LinearMap.range_eq_map] at key
  exact ((congrArg (G · _) Submodule.map_inf_eq_map_inf_comap).trans (G.map_left ..)).trans_le key

variable [NeZero k] {x : X.Lim → R₂} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim} {τ : ℚ} {B : ℝ} {κ : ℚ → (consts X.Lim)ˣ}

omit [NeZero k] in
theorem Sees.exists_rows {M : Presentation X.Lim Λ k} (h : Sees x 𝓢 Φ Φ' M a θ T τ B μ κ) (r) {z : Fin n → Fin k → consts X.Lim}
    (off : ∀ i l, Lies (range fun s => even (even s))ᶜ (z i l).1 ∧ μ.π (T + a) (T + a) 1 * z i l = z i l) (link : ∀ i l, ∃ q : consts X.Lim, ∀ t, (κ t).1 * z i l = moveConsts even (moveConsts odd q) * (κ t).1) :
    ∃ A, RowsIn μ.𝓡 A ∧ (∀ x ∈ A, x.deg = 0) ∧ ∀ t ≤ τ, let I := (flatSpan M r z).map (entrywise Unit M (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1))))
      I ≤ flatSpan M r z ∧ spans M μ.π A t = I.map (entrywise Unit M (κ t)) := by
  choose q link using link
  obtain ⟨e, unit⟩ := h.unit
  have const (t) (c : consts X.Lim) : μ.π t t c = moveConsts even c * μ.π t t 1 := Subtype.ext (μ.is.const c.2 (μ.full _ c.2) t)
  refine ⟨range fun i => ⟨some r, 0, fun _ l => (e * q i l).1⟩, ⟨⟨finite_range _, forall_mem_range.2 fun i => ⟨le_rfl, fun _ l => full_sections _ (e * q i l).2⟩⟩,
    forall_mem_range.2 fun i _ l => μ.full _ (e * q i l).2⟩, forall_mem_range.2 fun _ => rfl, fun t l => ⟨?_, ?_⟩⟩
  · let c := moveConsts even ⟨_, (h.one l).1⟩
    have lies : Lies (range fun s => even (even s)) (moveConsts even c).1 := (QuaternionForms.lies_move even (Grand.Variety.lies_ev _)).mono (range_comp ..).ge
    have comm (i l) : μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)) * z i l = z i l * moveConsts even c := (congrArg (· * _) (const _ c)).trans <| by
      rw [mul_assoc, (off i l).2]; exact Subtype.ext (lies.apart (off i l).1 disjoint_compl_right).comm
    simp only [Submodule.map_iSup, map_lin, comm]
    exact iSup_mono fun i => Submodule.map_le_iff_le_comap.2 fun w m =>
      ⟨_, isShut_const_elim M (some r) (lies.mono (by rintro _ ⟨u, rfl⟩; simp [unshared])) w m, funext fun _ => (lin_right ..).symm⟩
  have eq (i s) : (κ t).1 * (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)) * z i s) = μ.π t t (od (e * q i s).1) * κ t := by
    obtain ⟨u, -, one⟩ := μ.is.one_eq t
    have comm : Commute (moveConsts even (moveConsts odd (q i s))) (μ.π t t 1) := Subtype.ext (show Commute _ (μ.π t t 1).1 from one ▸ Grand.Variety.commute_evenEmbedding_oddEmbedding ..)
    have const (c : consts X.Lim) : μ.π t t (od c.1) = _ := const t (moveConsts odd c)
    rw [← mul_assoc, unit t l, mul_assoc, link, const, const, map_mul, map_mul]; simp only [mul_assoc, comm.left_comm]
  simp only [spans, iSup_range, Submodule.map_iSup, map_lin, eq, Row.span, sub_zero]
  refine iSup_congr fun i => (lin_unit M (isShut_const_elim M (some r)) _ (h.off t)).symm

theorem Sees.taut {E : ι → Set _} {𝓓 w σ A δ} {I : Submodule Λ (Unit → J.W)} (h : ∀ j, Sees x 𝓢 Φ Φ' (J.side j) a θ T τ B μ κ) (taut : IsTaut (J.side true) G 𝓓 w σ)
    (fin : G (⊤ : Submodule Λ J.W) ⊥ ≠ ∞) (pos : 0 ≤ w) (pδ : 0 ≤ δ) (low : ∀ t ∈ 𝓓, t ≤ τ) (top : τ ≤ μ.τ) (sub : ∀ i, ∀ p ∈ E i, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2)
    (gen : RowsIn μ.𝓡 (Formal.inner x Φ' (J.side true) a θ T E).gen) (rel : ∀ j, RowsIn μ.𝓡 (Formal.inner x Φ' (J.side j) a θ T E).rel) (rows : RowsIn μ.𝓡 A) (zero : ∀ x ∈ A, x.deg = 0)
    (eq : ∀ t ≤ τ, let I' := I.map (entrywise Unit (J.side true) (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1))))
      I' ≤ I ∧ spans (J.side true) μ.π A t = I'.map (entrywise Unit (J.side true) (κ t))) (le : I ≤ (inside (J.side true) a θ μ.π).top T) (f : ℚ → Formula X.Lim)
    (link : ∀ t ∈ 𝓓, ∀ j, let N j := inside (J.side j) a θ μ.π
      G ((N j).top T) (I ⊔ (N j).bot T) ≤ .ofReal (μ.ν * δ) ∧ G (I ⊓ (f t).val (N j) T) ((f t).val (N !j) T) ≤ 5 * .ofReal (μ.ν * δ))
    (near : ∀ t ∈ 𝓓, ∀ j, let N := inside (J.side j) a θ μ.π; let Z := ⨅ i, ((N.box Φ).cut (E i)).bot (t, T)
      G ((N.box Φ).part (t, T) ⊓ Z) ((f t).val N T) ≤ 0 ∧ G ((N.box Φ).part (t, T) ⊓ (f t).val N T) Z ≤ .ofReal (μ.ν * δ)) :
    |σ (.inner x Φ' (J.side true) a θ T E) - σ (.inner x Φ' (J.side false) a θ T E)| ≤ 𝓓.card * (12 * (6 * δ)) := by
  refine taut.link (μ := μ) fin pos (fun t m => (low t m).trans top) (by positivity) (C := fun j => ⋃ i, Row.single i '' blurRows x Φ' (J.side j) a θ T (E i))
    gen (rows.pick fun _ : ι => ()) rel (by rintro _ (rfl | ⟨x, m, rfl⟩); exacts [rfl, zero x m]) fun t m => ?_
  have l := low t m
  obtain ⟨stable, eq⟩ := eq t l
  let ψ := spread Λ ι J.W ∘ₗ entrywise Unit (J.side true) (κ t)
  let C (j) := spans (J.side true) μ.π (⋃ i, Row.single i '' blurRows x Φ' (J.side j) a θ T (E i)) t
  set e := entrywise Unit (J.side true) (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)))
  let U : Submodule Λ (Unit → J.W) := (inside (J.side true) a θ μ.π).top T
  obtain ⟨Z, V, bot, link, near⟩ : ∃ Z V : Bool → Submodule Λ (Unit → J.W), (∀ j, ∀ ξ ∈ U.map e, ψ ξ ∈ C j ↔ ξ ∈ Z j) ∧
      (∀ j, G U (I ⊔ (Z j).comap e) ≤ .ofReal (μ.ν * δ) ∧ G (I ⊓ V j) (V !j) ≤ 5 * .ofReal (μ.ν * δ)) ∧
        ∀ j, G (U.map e ⊓ Z j) (V j) ≤ 0 ∧ G (U.map e ⊓ V j) (Z j) ≤ .ofReal (μ.ν * δ) :=
    ⟨fun j => ⨅ i, (((inside (J.side j) a θ μ.π).box Φ).cut (E i)).bot (t, T), fun j => (f t).val (inside (J.side j) a θ μ.π) T,
      fun j ξ m => (mem_spans_pi μ.is.isRep).trans ((forall_congr' fun i => (h j).mem_rows (ξ := ξ) l (sub i) m).trans (Submodule.mem_iInf _).symm),
      fun j => (link t m j).imp_left (G.anti_right (sup_le_sup_left (by
        exact fun ξ m => (Submodule.mem_iInf _).2 fun _ => Submodule.mem_sup_left ((h j).laws.bot ((h j).maps.mem (𝓢.one_mem' (t, T))) ξ m)) I)).trans, near t m⟩
  rw [show spans (J.side true) μ.π {Row.diag ι (seed k x Φ' a θ T)} t = (U.map e).map ψ by rw [spans_diag, (h true).span_seed l, Submodule.map_comp]; rfl,
    show spans (J.side true) μ.π ((Row.pick fun _ : ι => ()) '' A) t = (I.map e).map ψ by rw [spans_pick, eq, Submodule.map_comp]; rfl,
    mul_left_comm, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_ofNat]
  replace le : I.map e ≤ U.map e := Submodule.map_mono le
  refine ⟨Submodule.map_mono le, fun j => ⟨?_, ?_⟩⟩
  · rw [G.map_left, G.map_left]
    refine le_trans (Fixed.le_of_inf G le_rfl fun ξ x y => ?_) ((link j).1.trans (le_mul_of_one_le_left' (by norm_num)))
    obtain ⟨u, a, v, b, rfl⟩ := Submodule.mem_sup.1 y
    exact add_mem (Submodule.mem_sup_left ⟨_, ⟨u, a, rfl⟩, rfl⟩) (Submodule.mem_sup_right ((bot j _ ((Submodule.add_mem_iff_right _ (le ⟨u, a, rfl⟩)).1 ⟨_, x, map_add e u v⟩)).2 b))
  rw [Submodule.map_inf_eq_map_inf_comap, G.map_left, show 6 * ENNReal.ofReal (μ.ν * δ) = 0 + (5 * .ofReal (μ.ν * δ) + .ofReal (μ.ν * δ)) by ring]
  refine (Fixed.through G _ (V j) _).trans (add_le_add (le_trans (G.mono_left ?_) (near j).1) ((Fixed.through G _ (V !j) _).trans
    (add_le_add (le_trans (G.mono_left ?_) (link j).2) (le_trans (Fixed.le_of_inf G ?_ ?_) (near !j).2))))
  exacts [fun ξ m => ⟨le m.1, (bot j ξ (le m.1)).1 m.2⟩, fun _ m => ⟨stable m.1.1, m.2⟩, fun _ m => ⟨le m.1.1.1, m.2⟩, fun ξ m => (bot _ ξ (le m.1.1.1)).2]

end FormsAsCovers.Summit.Robustness
