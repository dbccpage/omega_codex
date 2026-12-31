import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.GenericClosure

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound NearSectionPair Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P : Type} [OpField F] [OpField Ω] [Divisors P] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F}
  {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) (clears : T.Clears) {a b : Deg H} {𝒪 : Order Y.C F} {u : ℝ × ℝ} {r : ℝ}

theorem eq_of_mass {V : Type} [AddCommGroup V] [Module Fᵐᵒᵖ V] [IsLat F V] {x y : V} (h : ∀ ε > 0, mass (Fᵐᵒᵖ ∙ (x - y)) ≤ ε) : x = y :=
  sub_eq_zero.1 (QuaternionForms.saturated_bot (A := F) (((ENNReal.toReal_eq_zero_iff _).1 (ENNReal.toReal_nonneg.antisymm' (le_of_forall_gt_imp_ge_of_dense h))).resolve_right
    (Rk_ne_top (Submodule.fg_span_singleton _) _)) (Submodule.mem_span_singleton_self _))

theorem cancel_of_rk {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {x : Matrix γ α F} {c : Matrix α α F} {y z : Matrix α β F} (l : Mx.rk c ≤ Mx.rk (x * c)) (e : x * (c * y) = x * (c * z)) : c * y = c * z := by
  obtain ⟨p, q⟩ := And.intro (mass_map (Mx.lin x) (Mx.img c)) (mass_map (Mx.lin x) (Mx.img (c * (y - z))))
  have k := mass_mono (inf_le_inf_right (Mx.lin x).ker ((Mx.img_mul c (y - z)).trans_le LinearMap.map_le_range))
  rw [← Mx.img_mul, mass_img, mass_img] at p q
  rw [show x * (c * (y - z)) = 0 by rw [Matrix.mul_sub, Matrix.mul_sub, e, sub_self], Mx.rk_zero] at q
  rw [← sub_eq_zero, ← Matrix.mul_sub]; exact Mx.rk_eq_zero.1 ((Mx.rk_nonneg _).antisymm' (by change _ ≤ mass (Mx.img c ⊓ _) at k; linarith))

theorem exists_retraction {x : Matrix (Fin l) (Fin k) F} {p : Matrix (Fin k) (Fin k) F} (e : x * p = x) (le : Mx.rk p ≤ Mx.rk x) : ∃ w : Matrix (Fin k) (Fin l) F, w * x = p := by
  obtain ⟨z, k, -⟩ := Mx.regular x
  exact ⟨p * z, by rw [Matrix.mul_assoc, cancel_of_rk (x := x) (z := 1) (by rwa [e]) (by simp only [← Matrix.mul_assoc, e, k, Matrix.mul_one]), Matrix.mul_one]⟩

omit [Serves Y.C F] in
variable {W} in
theorem Plane.Presents.tendsto {N : ℝ × ℝ → Type} [∀ v, AddCommGroup (N v)] [∀ v, Module (Up Y.C)ᵐᵒᵖ (N v)] {G : Matrix (Fin k) (Fin l) (Up W.E)} {Ψ : ∀ v, _ →ₗ[(Up Y.C)ᵐᵒᵖ] N v}
    (h : W.Presents G Ψ) : Tendsto (fun v => len (Ψ v) / area v) atTop (𝓝 (Mx.rk G)) := (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε p => by
  obtain ⟨z, -, rank, k⟩ := h.kills (half_pos p)
  obtain ⟨u, ⟨m, null⟩, u0⟩ := (k.and (eventually_ge_atTop 0)).exists
  filter_upwards [(W.tendsto_block u0 m).eventually_const_le (sub_lt_self _ (half_pos p)), eventually_ge_atTop u, eventually_ge_atTop 1] with v big le one
  have pos := one_pos.trans_le (one_le_area one)
  have k := (len_comp (Ψ v) (W.block z u v)).2
  rw [W.Rk_top (u0.trans le), show len (Ψ v ∘ₗ W.block z u v) = 0 by rw [LinearMap.ext (f := Ψ v ∘ₗ _) (g := 0) (null v le)]; simp [len]] at k
  rw [le_div_iff₀ pos] at big; rw [Set.mem_Icc, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> nlinarith [h.large (u0.trans le)]

include W clears

theorem Plane.le_rk_mat (g : T.Generates L a) (A : T.Frame L 𝒪 a k) (B : T.Frame L 𝒪 b l) {f : T.Maps M a b} (h : ∀ x < r, ∃ᶠ n : ℕ in atTop, x ≤ len (f.lim L (n, n)) / n ^ 2) :
    r ≤ Mx.rk (NearSectionPair.mat A B f) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨m, e, -, -, frac⟩ := A.narrow one_pos (half_pos p)
  have t := ((tendsto_diag (W.presents clears B (e · |>.map f)).tendsto 1).add (g.tendsto_dim A)).sub (tendsto_diag (W.presents clears A e).tendsto 1)
  have le := isClosed_Ici.mem_of_frequently_of_tendsto (((h _ (sub_lt_self r (half_pos p))).and_eventually (tendsto_square.eventually_ge_atTop 1)).mono fun n ⟨k, one⟩ => k.trans <| by
    obtain ⟨v, eq⟩ : ∃ v, ((n : ℝ), (n : ℝ)) - 1 = v := ⟨_, rfl⟩
    have k := (len_comp (K := Up Y.C) (f.lim L (v + 1)) (W.sum L e v)).2
    rw [show f.lim L _ ∘ₗ W.sum L e v = W.sum L (e · |>.map f) v from LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, W.sum_apply, map_sum, W.Ψ_apply L _ (eq ▸ sub_nonneg.2 one)]; exact Finset.sum_congr rfl fun _ _ => (Maps.lim_trans ..).symm] at k
    replace k := k.2.trans_eq (congrArg _ (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds))
    rw [← add_div, ← sub_div, eq, eq_add_of_sub_eq eq]; gcongr; linarith) t
  have large := frac.rk_le
  rw [show mx B.G (e · |>.map f) = NearSectionPair.mat A B f * mx A.G e from Matrix.ext fun i j => (congrFun (mat_G A B f (e j)) i).symm] at le
  simp only [rk_hom, Set.mem_Ici] at le large; linarith [Mx.rk_mul_le_left (NearSectionPair.mat A B f) (mx A.G e)]

theorem Plane.exists_left (g : T.Generates L a) (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) {R : T.Room} {s} (p : 0 ≤ u) (h : R.Fresh a b s) (unit : IsUnit (Y.seq s) ∧ Y.seq s ∈ Y.wideSec 0)
    (e : a + T.deg u = b) : ∃ w : Matrix (Fin k) (Fin l) (Up F), w * sec A B s = A.one := by
  rw [sec_eq A B h.free]
  refine exists_retraction (mat_one ..) ((rk_hom ..).trans_le (W.le_rk_mat clears g A.1 B.1 fun x lt => Eventually.frequently ?_))
  refine (((g.tendsto_dim A.1).sub (clears.faithful g A.1 W p (eq_sub_of_add_eq' e ▸ h.sec) unit)).eventually_const_le (u := x) (by simpa)).mono fun n k => k.trans_eq ?_
  have sum := (mass_map (Free.act L (a + T.deg (n, n)) (b + T.deg (n, n)) (Y.seq s)) ⊤).trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [Submodule.map_top, top_inf_eq] at sum
  rw [← sub_div, congrArg (fun b => mass (Free.act L (a + T.deg (n, n)) b (Y.seq s)).ker) ((add_right_comm a ..).trans (congrArg (· + _) e)), ← sum, add_sub_cancel_right,
    LinearMap.ext (h.lim L (n, n))]; rfl

end FormsAsCovers.Summit.Prime.Yoneda
