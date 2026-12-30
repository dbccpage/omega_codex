import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.LatticeQuotientPair
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.TameSubmodules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Diagonal Compare Submodule
open scoped ENNReal NNReal

section
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {U U' W : Submodule R V} {a b : ℝ≥0∞}

variable {G} in
theorem gauge_step {Y} (h : G U Y ≤ a) (le : U ⊓ Y ≤ U' ⊔ W) (k : G U' W ≤ b) : G U W ≤ a + b := by
  grw [G.triangle U (U ⊓ Y), G.self_inf, le, G.sup_le_add, G.self, h, k, add_zero]

theorem gauge_trade (U W Γ Λ r r' : Submodule R V) : G U (W ⊓ Γ ⊔ r') ≤ G U (Γ ⊔ r') + (G U (W ⊔ r) + (G W Λ + G Γ Λ + G (Λ ⊓ (r ⊔ r')) ⊥)) := by
  refine gauge_step le_rfl le_sup_left (gauge_step (U' := (W ⊔ (W ⊔ Γ) ⊓ (r ⊔ r')) ⊓ Γ) (G.mono_left inf_le_left) ?_ ?_)
  · rintro _ ⟨⟨-, m⟩, k⟩
    obtain ⟨⟨g, i, x, j, rfl⟩, w, k, y, l, e⟩ := And.intro (mem_sup.1 m) (mem_sup.1 k)
    exact add_mem_sup ⟨mem_sup.2 ⟨w, k, g - w, ⟨sub_mem (mem_sup_right i) (mem_sup_left k), (show y - x = g - w by grind) ▸ sub_mem_sup l j⟩, by simp⟩, i⟩ (mem_sup_right j)
  refine (G.anti_right le_sup_left).trans ((G.inf_inf ..).trans ?_)
  grw [G.self, add_zero, G.sup_le_add, G.self, zero_add]
  exact (G.triangle _ (Λ ⊓ (r ⊔ r')) _).trans (add_le_add (by grw [G.inf_inf, G.self, add_zero, G.sup_le_add]) (G.anti_right bot_le))

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R
variable [BigLength R] {A S A' S' : Submodule R V} {N N' : Bool → Submodule R V} {η δ : ℝ≥0∞}

theorem length_le_add_of_ties (h : Compare.IsNearIsoToQuotients A S N η) (le : ∀ k, N k ≤ A) (fin : 𝔤 A ⊥ ≠ ∞) (k j) : 𝔤 (N k) ⊥ ≤ 𝔤 (N j) ⊥ + 2 * η := by
  have := gauge_step (h j).1 inf_le_right (gauge_step ((𝔤).mono_left inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ inf_le_left)) ((h k).2 j))
  refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top fin ((𝔤).anti_right (bot_le (a := N k)))) ?_
  rw [(𝔤).add_of_le (le k) bot_le, ← (𝔤).add_of_le (le j) bot_le]; grw [this]; exact le_of_eq (by ring)

theorem coker_ker_le_of_ties (h : Compare.IsNearIsoToQuotients A S N η) (h' : Compare.IsNearIsoToQuotients A' S' N' η) (near : 𝔤 S S' ≤ δ) (k j) (le : N k ≤ N' k) :
    𝔤 A' (A ⊔ N' k) ≤ 𝔤 A' (A ⊔ N' j) + 𝔤 (N j) (N' j) + (3 * η + δ) ∧ 𝔤 (A ⊓ N' k) (N k) ≤ 𝔤 (A ⊓ N' j) (N j) + (3 * η + δ) := by
  constructor
  · have first : 𝔤 (A ⊔ N' j) (S' ⊓ A ⊔ N' j) ≤ η + (δ + 𝔤 (N j) (N' j)) := by
      refine (gauge_step (Y := ⊤) ((𝔤).eq_zero le_top).le (inf_le_left.trans (sup_le_sup_left le_sup_right A))
        (((𝔤).triangle ..).trans (add_le_add (h j).1 (((𝔤).sup_sup ..).trans (add_le_add ?_ le_rfl))))).trans_eq (zero_add _)
      exact ((𝔤).inf_inf ..).trans (by rwa [Gauge.self, add_zero])
    refine (gauge_step (h' k).1 (inf_le_right.trans (sup_le_sup_left le_sup_right _)) (gauge_step (U' := S' ⊓ N' j)
      (((𝔤).mono_left inf_le_right).trans (((𝔤).triangle ..).trans (add_le_add le_rfl first))) ?_ (((𝔤).anti_right le_sup_right).trans ((h' j).2 k)))).trans_eq (by ring)
    rintro _ ⟨⟨m, -⟩, o⟩
    obtain ⟨x, i, y, l, rfl⟩ := mem_sup.1 o
    exact add_mem (mem_sup_right (mem_sup_left i.2)) (mem_sup_left ⟨(S'.add_mem_iff_right i.1).1 m, l⟩)
  refine (gauge_step (U' := S ⊓ (A ⊓ N' k)) (((𝔤).mono_left inf_le_left).trans (h k).1) ?_ <|
    gauge_step (U' := S' ⊓ N' k ⊓ (S ⊓ A)) (((𝔤).mono_left inf_le_left).trans near) (by order) <|
    gauge_step (U' := A ⊓ N' j ⊓ S) (((𝔤).mono_left inf_le_left).trans ((h' k).2 j)) (by order) <|
    gauge_step ((𝔤).mono_left inf_le_left) (show A ⊓ N' j ⊓ S ⊓ N j ≤ _ by order) ((h j).2 k)).trans_eq (by ring)
  rintro _ ⟨⟨-, m⟩, o⟩
  obtain ⟨x, i, y, l, rfl⟩ := mem_sup.1 o
  exact add_mem_sup ⟨i.1, i.2, ((N' k).add_mem_iff_left (le l)).1 m⟩ l
end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {a b e v : Deg H} {s : X.self.Fn} {u : X.self.Fnˣ} {J : ℝ≥0∞}

section
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {y : X.self.Fn →+* Module.End R V} (S : Lattice H y)

theorem row_maps {D} (m : s ∈ X.self.secs D) (le : a.1 + D ≤ b.1) : S.row a ≤ (S.row b).comap (y s) := by
  obtain ⟨s, m, rfl⟩ := m
  exact (S.stable (Tests.Filtration.of_mem (F := X.self.all) (b - a) s)).trans_eq
    (congrArg (fun s => (S.row b).comap (y (X.self.fn s))) (Tests.Filtration.value_of (X.self.sec_le (le_sub_iff_add_le'.2 le) m)))

theorem row_mono (le : a.1 ≤ b.1) : S.row a ≤ S.row b := fun _ m => by
  simpa using row_maps S (D := 0) ⟨1, X.self.all.one le_rfl, rfl⟩ ((add_zero _).trans_le le) m

theorem row_full (a c) : S.row a ≤ (S.row a).comap (y (emb X.self.C _ c)) := row_maps S (Summit.Model.Over.emb_const_mem_sections c) (add_zero _).le

variable (y) in
theorem injective_unit (u : X.self.Fnˣ) : Function.Injective (y u) := ((Module.End.isUnit_iff _).1 (u.isUnit.map y)).1

theorem map_map (U : Submodule R V) (s t) : (U.map (y s)).map (y t) = U.map (y (t * s)) := by rw [map_mul, Module.End.mul_eq_comp, map_comp]

@[simp] theorem map_unit (U : Submodule R V) (u : X.self.Fnˣ) : (U.map (y u)).map (y ↑u⁻¹) = U := by simp [map_map, Module.End.one_eq_id]
end

def HasOrder (e v : Deg H) (u : X.self.Fnˣ) : Prop := ∃ σ : X.self.Fnˣ, σ.1 ∈ X.self.secs e ∧ (σ * u).1 ∈ X.self.secs ↑(e + v)

variable {A : Native X} (S : Lattice H A.y)
local notation "𝔤" => Grand.ParametrisedFamilies.gauge (Native.R A)

theorem len_map (U : A.Sub) (u : X.self.Fnˣ) : 𝔤 (U.map (A.y u)) ⊥ = 𝔤 U ⊥ := by simpa using (𝔤).map_eq (injective_unit A.y u) U ⊥

theorem len_row_le (m : u.1 ∈ X.self.secs e) (eq : a + e = b) : 𝔤 (S.row a) ⊥ ≤ 𝔤 (S.row b) ⊥ :=
  (len_map _ u).ge.trans ((𝔤).mono_left (map_le_iff_le_comap.2 (row_maps S m (congrArg Subtype.val eq).le)))

theorem HasOrder.len_le (h : HasOrder e v u) (eq : a + (e + v) = b := by module) : 𝔤 (S.row a) ⊥ ≤ 𝔤 (S.row b) ⊥ := h.elim fun _ k => len_row_le S k.2 eq

theorem HasOrder.gauge_le (h : HasOrder e v u) (eq : a + v = b) (fin : 𝔤 (S.row b) ⊥ ≠ ∞) (jump : 𝔤 (S.row (b + e)) ⊥ ≤ 𝔤 (S.row b) ⊥ + J) :
    𝔤 ((S.row a).map (A.y u)) (S.row b) ≤ J := by
  obtain ⟨σ, den, num⟩ := h
  rw [← (𝔤).add_of_le (map_le_iff_le_comap.2 (row_maps S (a := b) den le_rfl)) bot_le, len_map, add_comm, ENNReal.add_le_add_iff_left fin] at jump
  rw [← (𝔤).map_eq (injective_unit A.y σ), map_map]
  exact ((𝔤).mono_left (map_le_iff_le_comap.2 (row_maps S num (congrArg Subtype.val (show a + (e + v) = b + e by rw [← eq]; abel)).le))).trans jump

theorem HasOrder.near (h : HasOrder e v u) (k : HasOrder e (-v) u⁻¹) (fin : ∀ a, 𝔤 (S.row a) ⊥ ≠ ∞) (jump : 𝔤 (S.row (a + e + e)) ⊥ ≤ 𝔤 (S.row (a - e)) ⊥ + J) :
    letI U := (S.row (a + v)).map (A.y ↑u⁻¹); 𝔤 U (S.row a) ≤ J ∧ 𝔤 (S.row a) U ≤ J := by
  obtain ⟨σ, den, -⟩ := id h
  refine ⟨k.gauge_le S (by abel) (fin _) ((len_row_le S den rfl).trans (jump.trans (add_le_add (len_row_le S den (by abel)) le_rfl))), ?_⟩
  simpa using ((𝔤).map_le (A.y ↑u⁻¹) ..).trans (h.gauge_le S (a := a) rfl (fin _) ((k.len_le S).trans (jump.trans (add_le_add (h.len_le S) le_rfl))))

end FormsAsCovers.Summit.Robustness.Join
