import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.JetLattice

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {B C P : Profile Z} {w : ℕ} {g : 𝔖}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {e : Const L} {j : ℕ → Entire L} {u v ι : Poly (Entire L)} {a : Entire L} {ε δ : ℝ}
  {J J' : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))} {X Y : Submodule Lᵐᵒᵖ (Poly L)}

def Near (J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))) (ε : ℝ) (v : Poly (Entire L)) : Prop := ∃ p : Entire L, ‖(1 - p : L)‖ ≤ ε ∧ op p • v ∈ J

namespace Near

theorem of_mem (m : v ∈ J) : Near J 0 v := ⟨1, by simpa⟩
theorem mono (h : Near J ε v) (l : ε ≤ δ) : Near J δ v := h.imp fun _ h => ⟨h.1.trans l, h.2⟩

theorem small (l : ‖(a : L)‖ ≤ ε) : Near J ε (op a • v) :=
  let ⟨p, r, e⟩ := exists_kernel (a : L); ⟨p, r.trans l, by simp [op_smul_op_smul, -op_mul, show a * p = 0 from CSubring.Ty.ext e]⟩

theorem mul (h : Near J ε v) (a : Entire L) : Near J ε (op a • v) := by
  obtain ⟨p, l, m⟩ := h
  obtain ⟨q, r, e⟩ := exists_kernel ((1 - p) * a : L)
  refine ⟨q, r.trans ((rank_mul_le_left ..).trans l), ?_⟩
  rw [op_smul_op_smul, show a * q = p * (a * q) from CSubring.Ty.ext (by simpa [sub_mul, sub_eq_zero, mul_assoc] using e), ← op_smul_op_smul]
  exact J.smul_mem _ m

theorem add (h : Near J ε u) (k : Near J δ v) : Near J (ε + δ) (u + v) := by
  obtain ⟨p, l, m⟩ := h
  obtain ⟨q, r, n⟩ := k.mul p
  exact ⟨p * q, le_trans (by simpa using rank_mul_sub_le (1 : L) 1 p q) (add_le_add l r), by simpa [mul_smul] using add_mem (J.smul_mem (op q) m) n⟩

theorem sum {v : ℕ → Poly (Entire L)} (h : ∀ i < w, Near J ε (v i)) : Near J (w * ε) (∑ i ∈ .range w, v i) := by
  induction w with
  | zero => simpa using of_mem J.zero_mem
  | succ w i => simpa [Finset.sum_range_succ, add_mul] using (i (by grind)).add (h w (by simp))

theorem of_mul (l : ‖(1 - a : L)‖ ≤ δ) (h : Near J ε (op a • v)) : Near J (δ + ε) v :=
  let ⟨q, r, m⟩ := h; ⟨a * q, le_trans (by simpa using rank_mul_sub_le (1 : L) 1 a q) (add_le_add l r), op_smul_op_smul v a q ▸ m⟩

theorem copy (h : Near (J ⊔ J') ε v) {I I' : Submodule (Entire L)ᵐᵒᵖ _} (k : ∀ v ∈ J, g • v ∈ I) (k' : ∀ v ∈ J', g • v ∈ I') : Near (I ⊔ I') ε (g • v) := by
  obtain ⟨p, r, m⟩ := h
  obtain ⟨x, a, y, b, e⟩ := Submodule.mem_sup.1 m
  rw [← rank_smul g] at r
  exact ⟨g • p, by simpa [smul_sub] using r, Submodule.mem_sup.2 ⟨_, k x a, _, k' y b, by rw [← smul_add, e, copy_mul]⟩⟩

end Near

variable (R : Rules α κ) {f : Two L}

abbrev diag : Two L →ᵣ Entire L := (Var.id L).pair (.id L)

theorem near_entry {β A : Profile Z} (h : β.FitsInside B.adj A) (k : A.FitsInside C P) (one : B.mass ≤ 1) (s : Kills (R.T.K' β) w (j ·))
    (m : v ∈ R.T.lat P w) (p : j ⫫ R.frame) (o : 0 < ε) (i) : Near (entPart (R.K B) ⊔ entPart (R.K C)) ε (.single i (dot j v)) := by
  let Ψ : Poly₂ (Entire L) →ₗ[(Entire L)ᵐᵒᵖ] Poly (Entire L) := ∑ n ∈ .range w, j n • LinearMap.proj n
  have eq V : Ψ V = ∑ n ∈ .range w, j n • V n := by simp [Ψ]
  have le : entSpan (R.T.D A w) ⊔ box ⊤ (entPart (R.K (0 + C))) ≤ (entPart (R.K B) ⊔ entPart (R.K C)).comap Ψ := by
    refine sup_le (Submodule.span_le.2 fun V ⟨d, m, e⟩ => Submodule.mem_sup_left ?_) fun V m => Submodule.mem_sup_right ?_
    · obtain ⟨w', r⟩ := exists_rows m
      replace r n := width_mono w'.le_succ (r n)
      obtain ⟨q, i, rank⟩ := exists_idempotent (Const L) B.mass_nonneg one
      obtain ⟨g, a⟩ := exists_apart_copy q (R.swap • R.frame, j)
      obtain ⟨j', ι, t, a, -⟩ := exists_jet (B := B) (e := g • q) (by rw [← smul_mul', i]) (by simpa) w'.succ_pos (apart_prod.2 ⟨R.apart, p.symm⟩) a
      rw [apart_prod] at a
      obtain ⟨u, n, z⟩ := form_eq (j := j) (.id L) (.id L) R h m r t.kills a.1
      have l : Ψ V ∈ width _ w'.succ := mem_width.2 fun i l => by simp [eq, e, mem_width.1 (r _) i l]
      have comm n i : Commute (j' i) (j n) := ((a.2.apply i).symm.apply n).symm.comm
      have : dot j' (Ψ V) = 0 := by
        rw [← pairing_self (.id L) s n.1 (lat_le n), ← z, dot_eq l, form, Finset.sum_comm]
        simp [eq, e, Finset.mul_sum, ← mul_assoc, (comm _ _).eq]
      simpa [this] using t.sub l
    · rw [eq]
      exact sum_mem fun n _ => by simpa [ofEnt_left] using R.mul_mem (CSubring.Ty.coe_apart (p.apply n)) ((mem_box.1 m).2 n)
  obtain ⟨t, q, r, l⟩ := R.binomial (A := 0) (v := (v · • .single i 1)) k
    (mem_box.2 ⟨fun l => ⟨_, Submodule.smul_mem _ (op (Finsupp.single i 1 l)) m, fun _ => rfl⟩, by simp⟩) o
  obtain ⟨V, n, _, x, e⟩ := Submodule.mem_sup.1 (l (Submodule.mem_span_singleton_self _))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 x
  have := (Near.of_mem (Submodule.mem_comap.1 (le n))).add ((Near.small (v := Ψ t) (a := (entire L).ofConst q) r).mul a.unop)
  rw [← map_smul, ← map_smul, ← map_add, MulOpposite.op_unop, e] at this
  simpa [eq, dot_eq (lat_le m), Finsupp.single_finsetSum] using this

theorem near_single (h : B.adj.FitsInside C P) (one : B.mass ≤ 1) (m : f ∈ R.T.ideal P) (o : 0 < ε) (i) :
    Near (entPart (R.K B) ⊔ entPart (R.K C)) ε (.single i (diag f)) := by
  let I : RIdeal (Entire L) := .mk' {a | ∀ ε > 0, Near (entPart (R.K B) ⊔ entPart (R.K C)) ε (.single i a)}
    (fun _ o => (Near.of_mem (by simp)).mono o.le) (fun _ h _ k ε o => by simpa using (h _ (half_pos o)).add (k _ (half_pos o)))
    fun _ h a ε o => by simpa using (h ε o).mul a
  obtain ⟨A, _, _, l, l₁, l₂, h⟩ := h.exists_room
  obtain ⟨_, _, s, gen, le⟩ := exists_gens R (P := P) fun _ k => l.thin_left.mono fun _ h => And.intro k h
  obtain ⟨g, d⟩ := exists_apart_copy s R.frame
  have : ⨆ n, img ((g • s) n) ≤ RIdeal.pull diag I := iSup_le fun n => img_le.2 fun ε o => by
    obtain ⟨Q, β, j, v, -, k, x, m, e⟩ := gen n
    obtain ⟨g', w, j, v, t, m, p, q, eq⟩ := exists_outer (x.entry_mem m) R.apart
    obtain ⟨τ, e₁, e₂⟩ := (pairing_apart (Two.x L) (Two.y L) p q).exists_glue (g := g * g'⁻¹) (h := 1) (by simpa [← eq, mul_smul, e] using d.apply n)
    have : diag ((g • s) n) = τ • dot j v := by
      rw [show dot j v = diag (entry j v) from (pair_entry ..).symm, ← map_smul, e₁]; simp [← eq, mul_smul, e]
    have copy P v (m : v ∈ entPart (R.K P)) : τ • v ∈ entPart (R.K P) := by simpa [ofEnt_copy] using R.smul_mem e₂ m
    rw [this, ← Finsupp.smul_single τ]
    exact (near_entry R k.2 (h.mono le_rfl l₁.le (l₂.trans k.1).le) one t m p o i).copy (copy B) (copy C)
  obtain ⟨a, m, s⟩ := copy_mem_hull (le (copy_mem_ideal g⁻¹ m)) g _ (half_pos o)
  simpa using (this m _ (half_pos o)).add (.small (v := .single i 1) (small_iff.1 (s.map diag (by simp))))

theorem near_wide (B) (o : 0 < ε) : ∃ w₀, ∀ w ≥ w₀, ∀ v ∈ width _ w, Near (width _ w₀ ⊔ entPart (R.K B ⊓ width L w)) ε v := by
  refine (R.wide B o).imp fun w₀ wide w l v m => ?_
  obtain ⟨t, q, r, wide⟩ := wide w
  obtain ⟨_, s', _, x', e⟩ := Submodule.mem_sup.1 (wide m)
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 x'
  obtain ⟨p, r, n⟩ : Near (width _ w₀ ⊔ entPart (R.K B)) (0 + ε) v := e ▸ (Near.of_mem s').add ((Near.small (a := (entire L).ofConst q) r).mul x.unop)
  obtain ⟨u, s, k, n, e⟩ := Submodule.mem_sup.1 n
  exact ⟨p, by simpa using r, Submodule.mem_sup.2 ⟨u, s, k,
    ⟨n, ofEnt_mem_width.2 ((Submodule.add_mem_iff_right _ (width_mono l s)).1 (e ▸ Submodule.smul_mem _ _ m))⟩, e⟩⟩

theorem eventually_near (h : B.adj.FitsInside C P) (one : B.mass ≤ 1) (m : f ∈ R.T.ideal P) (p : f ⫫ R.swap • R.frame) (o : 0 < ε) :
    ∀ᶠ w in atTop, ∀ v ∈ width _ w, Near (R.T.lat B w ⊔ R.T.lat C w) ε (diag f • v) := by
  obtain ⟨f, rfl⟩ := MulAction.surjective R.swap f
  replace p : diag f ⫫ R.frame := NHom.apart _ (smul_apart_smul.1 p)
  obtain ⟨w₀, wide⟩ := near_wide R B (half_pos o)
  obtain ⟨δ, pos, le⟩ := exists_pos_mul_lt (half_pos o) w₀
  have (i : Fin w₀) : ∀ᶠ w in atTop, Near (entPart (R.K B ⊓ width L w) ⊔ entPart (R.K C ⊓ width L w)) δ (.single i (diag f)) := by
    obtain ⟨p, r, m⟩ := near_single R h one ((copy_mem_ideal_iff _).1 m) pos i
    obtain ⟨x, s, y, t, e⟩ := Submodule.mem_sup.1 m
    filter_upwards [eventually_width (ofEnt x), eventually_width (ofEnt y)] with w l k using ⟨p, r, Submodule.mem_sup.2 ⟨x, ⟨s, l⟩, y, ⟨t, k⟩, e⟩⟩
  filter_upwards [eventually_all.2 this, eventually_ge_atTop w₀] with w near l v m
  have copy P v (m : v ∈ entPart (R.K P ⊓ width L w)) : R.swap • v ∈ R.T.lat P w := by simpa [mem_lat, R.T.mem_K', ← ofEnt_copy, copy_mem_width] using m
  rw [map_smul, ← swap_swap_smul (T := R.T) (z := v), ← copy_left]
  generalize diag f = a at p near
  obtain ⟨y, r, n⟩ := wide w l _ ((copy_mem_width (g := R.swap)).2 m)
  obtain ⟨u, s, k, n, e⟩ := Submodule.mem_sup.1 n
  refine .copy (.mono (.of_mul (ε := w₀ * δ + 0) r ?_) (by linarith)) (copy B) (copy C)
  rw [← smul_comm a (op y), ← e, smul_add, ← sum_single s, Finset.smul_sum]
  refine .add (.sum fun i l => ?_) (.of_mem (Submodule.mem_sup_left (mem_entPart.2 ?_)))
  · rw [smul_comm, Finsupp.smul_single_one]; exact (near ⟨i, l⟩).mul (u i)
  · rw [ofEnt_left]; exact ⟨R.mul_mem (CSubring.Ty.coe_apart p) n.1, mul_mem_width n.2 _⟩

end QuaternionForms.Global.Charts.Bounds
